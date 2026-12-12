"""Rebuild the proofs from source in an empty directory. Requires Python 3.11+."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

base = Path(__file__).resolve().parent
pin = "88b71da28ca7eb99d13d92c3c7d012da26cdc6fd"
url = "https://github.com/QingCaiA/near-perfect-limits.git"
pkg = "nearPerfectLimits"
library = [*sorted(p.relative_to(base) for p in (base / "Branches").glob("*.lean")),
           Path("Branches.lean")]
files = library + [Path(s) for s in ("Audit.lean", "Statements.lean", "lakefile.toml",
                                    "lake-manifest.json", "lean-toolchain", "verify.py")]
env = os.environ.copy()
env.pop("LEAN_PATH", None)
env.pop("LEAN_SRC_PATH", None)
env["LEAN_NUM_THREADS"] = "2"
env["GIT_TERMINAL_PROMPT"] = "0"


def read(p):
    return p.read_bytes().replace(b"\r\n", b"\n")


def check(ok, reason):
    if not ok:
        raise SystemExit(reason)


def execute(args, cwd):
    result = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            env=env, encoding="utf-8")
    check(result.returncode == 0, result.stdout + "\nFailed: " + args[0])
    return result.stdout.strip()


def run(command, *markers):
    print(command, flush=True)
    out = execute(command.split(), work)
    for token in ("sorryAx", "error:", "warning:", str(work), str(base)):
        check(token not in out, "Unexpected output:\n" + out)
    for marker in markers:
        check(marker in out, "Missing " + marker + "\n" + out)
    return "$ " + command + "\n" + out + "\nexit 0\n"


def digest(items):
    return "".join(hashlib.sha256(data).hexdigest() + "  " + p.as_posix() + "\n"
                   for p, data in sorted(items.items(), key=lambda kv: kv[0].as_posix()))


def inspect(data, ns):
    banned = (r"\b(axiom|sorry|admit|sorryAx|partial|unsafe|implemented_by|extern|"
              r"native_decide|ofReduceBool|ofReduceNat|skipKernelTC|trustCompiler|"
              r"run_cmd|run_tac|set_option|macro|elab)\b")
    defs, thms = [], []
    for p, blob in data.items():
        src = blob.decode()
        check(not re.search(banned, src), "Inspect forbidden syntax in " + str(p))
        defs += re.findall(r"^(?:def|abbrev) ([^\s:(]+)", src, re.M)
        thms += re.findall(r"^theorem ([^\s:(]+)", src, re.M)
    return ([ns+"."+x for x in defs], [ns+"."+x for x in thms])


parser = argparse.ArgumentParser()
parser.add_argument("--record", action="store_true", help="save all new logs")
parser.add_argument("--index", action="store_true", help="generate Statements.lean only")
args = parser.parse_args()
defs, thms = inspect({p: read(base/p) for p in library}, "Branches")
upstream = "Prime IsSigma Witness OmegaLE OmegaEq RenChen geom size prec step iter cap"
inventory = "import Branches\n\n"
inventory += "".join("#print Near."+s+"\n" for s in upstream.split())
inventory += "".join("#print "+s+"\n" for s in defs)
inventory += "".join("\n#check "+s+"\n#print axioms "+s+"\n" for s in thms)
if args.index:
    (base/"Statements.lean").write_bytes(inventory.encode())
    raise SystemExit(0)
inputs = {p: read(base/p) for p in files}
check(inputs[Path("Statements.lean")].decode() == inventory, "Stale declaration inventory")
[dep] = json.loads(inputs[Path("lake-manifest.json")])["packages"]
[req] = tomllib.loads(inputs[Path("lakefile.toml")].decode())["require"]
check((dep["url"], dep["rev"], dep["name"]) == (url, pin, pkg), "Manifest changed")
check(req == dict(git=url, rev=pin, name=pkg), "Dependency declaration changed")
reports = {"sha256": digest(inputs)}

with tempfile.TemporaryDirectory(dir=base, prefix=".check-") as tmp:
    work = Path(tmp)
    for p, data in inputs.items():
        (work/p).parent.mkdir(parents=True, exist_ok=True)
        (work/p).write_bytes(data)
    rel = Path(".lake/packages") / pkg
    repo = work/rel
    # A local repository supplies only Git objects, never compiled artifacts.
    if (base/rel/".git").exists():
        execute(["git", "clone", "-q", "--no-hardlinks", "--no-checkout",
                 str(base/rel), rel.as_posix()], work)
        execute(["git", "remote", "set-url", "origin", url], repo)
        execute(["git", "checkout", "-q", "--detach", pin], repo)
    else:
        execute(["git", "init", "-q", rel.as_posix()], work)
        execute(["git", "remote", "add", "origin", url], repo)
        execute(["git", "fetch", "-q", "--depth=1", "origin", pin], repo)
        execute(["git", "checkout", "-q", "--detach", pin], repo)
    check(execute(["git", "rev-parse", "HEAD"], repo) == pin, "Wrong dependency")
    check(not list(work.rglob("*.olean")), "Unexpected precompiled objects")
    near = [Path("Near.lean"), *sorted(p.relative_to(repo) for p in (repo/"Near").glob("*.lean"))]
    near_inputs = {p: read(repo/p) for p in near}
    inspect(near_inputs, "Near")
    check(len(near) == 14, "Unexpected Near module count")
    reports["dependency"] = url + "\n" + pin + "\n" + digest(near_inputs)
    modules = [".".join(p.with_suffix("").parts) for p in library+near]
    reports["build"] = "Empty build trees. LEAN_NUM_THREADS=2\n"
    reports["build"] += run("lean --version", "4.36.0", "611c117b")
    reports["build"] += run("lake --version", "4.36.0")
    reports["build"] += run("lake build", "Build completed successfully",
                            *["Built " + m + " (" for m in modules])
    check(execute(["git", "rev-parse", "HEAD"], repo) == pin, "Dependency moved")
    check(not execute(["git", "status", "--porcelain", "--untracked-files=no"], repo),
          "Modified dependency sources")
    reports["statements"] = run("lake env lean Statements.lean", *["'"+t+"'" for t in thms])
    reports["axioms"] = run("lake env lean Audit.lean", f"PASS modules={len(modules)} ",
                            *["Checking " + m + " (" for m in modules])
    reports["replay"] = run("lake env leanchecker --fresh --verbose Branches",
                            "replaying Branches with --fresh")
    check(all(read(work/p) == blob for p, blob in inputs.items()), "Build changed source inputs")
    check(all(read(repo/p) == blob for p, blob in near_inputs.items()), "Changed dependency")

dest = base/"verification"
if args.record:
    dest.mkdir(exist_ok=True)
    for name, report in reports.items():
        (dest/(name+".txt")).write_bytes(report.encode())
else:
    for name in ("sha256", "dependency"):
        check(read(dest/(name+".txt")) == reports[name].encode(), "Mismatch: " + name)
print(f"PASS {len(defs)} local definitions and {len(thms)} public theorem reports")
print(reports["axioms"].splitlines()[-2])
print("PASS fresh replay of Branches and its imports")
