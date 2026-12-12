# Near-perfect numbers with three distinct prime factors

[中文论文与证明思路](RESULTS.zh-CN.md) · [查新报告](PRIORITY.md) · [Theorem map](CLAIMS.md) · [Checked signatures](verification/statements.txt)

**A classification in the range $2048\le D\le U$, and a finiteness equivalence for all $D\le U$.** This is partial progress on [Ren and Chen, Conjecture 1.3 (2013)](https://doi.org/10.1017/S0004972713000178). The conjecture remains unresolved here, including at three distinct primes.

A witness consists of positive integers $n,d$ with $d\mid n$, $d<n$ and $\sigma(n)=2n+d$. Write $n=Um$ with $U=2^a$ and $m$ odd. Set $D=n/d$. Let $\omega$ count distinct prime divisors.

## The classification

Fix any $R\ge4096$. The following conditions on $(n,d)$ are equivalent.

1. It is a witness with $\omega(n)=3$, $D\le U$ and $2D=R$.
2. $R$ is a power of two, $x=4R-1$ and $y=(4R+1)/3$ are primes, and
   $$n=8R^2xy,\qquad d=16Rxy.$$

The condition on $y$ includes integrality. There is no assumption on either odd exponent, the smallest odd prime, or $\gcd(n,2D+1)$. Each $D\ge2048$ yields at most one such witness. If an odd prime square divides a three-prime witness with $D\le U$, then $n\le\mathrm{cap}(3,2047)$.

[Li and Liao (2015), pp. 757–758](https://koreascience.or.kr/article/JAKO201520448049067.pdf#page=7) already discuss the prime-pair construction. The proposed contribution is **necessity with unrestricted odd exponents** throughout the stated range. See the [priority review](PRIORITY.md) for their earlier criteria, the parameter transcription issue, and later work.

## What remains

For $\omega(n)=3$, boundedness of **all** witnesses with $D\le U$ is equivalent to boundedness of the exponents $r$ for which both

$$2^r-1 \quad\text{and}\quad (2^r+1)/3$$

are primes. The full conjecture at three prime factors is equivalent to this condition **and** boundedness for $D>U$. Neither condition is proved. The pair condition concerns the intersection of two exponent sets. No hypothesis about the New Mersenne Conjecture is used.

## A restriction for every prime count $k\ge3$

Put $A=2U-1$. For $4\le D\le U$, one has $\gcd(A,2D+1)\in\{1,3\}$ and $A\mid3m$. For $32\le D\le U<2D^2$, $A$ is prime and occurs in $m$ to a positive even exponent. In particular, for **each fixed** $k\ge3$, squarefree $m$ and $D\le U<2D^2$ imply $n\le\mathrm{cap}(k,31)$. The bound function comes from [near-perfect-limits](https://github.com/QingCaiA/near-perfect-limits/tree/88b71da28ca7eb99d13d92c3c7d012da26cdc6fd).

## Reproduce

Use Git, Python 3.11 or newer and [Lean 4.36.0](lean-toolchain) with its bundled Lake and Std. Run from the repository root.

```sh
python verify.py
```

The driver uses two Lean threads. It creates an empty directory, checks out the pinned dependency from Git objects or fetches it from GitHub, builds both libraries from source, verifies the public inventory, checks transitive axioms and replays the entire import closure in a fresh Lean kernel. A first run needs network access to the dependency. Use `python verify.py --record` to refresh the logs. The optional `--index` mode only regenerates `Statements.lean`.

[Build](verification/build.txt) · [Statements](verification/statements.txt) · [Axioms](verification/axioms.txt) · [Replay](verification/replay.txt) · [Input hashes](verification/sha256.txt) · [Dependency hashes](verification/dependency.txt)

The audit covers 22 modules, including 14 imported project modules. It permits only `propext`, `Classical.choice` and `Quot.sound`. The diagnostic files are separate from the proof library. Fresh replay uses Lean's own kernel. It cannot establish historical priority or certify a translation from informal mathematics by itself.

## Credit and terms

QingCaiA · 2026. Codex contributed the mathematical investigation, Lean proofs, verification tooling and exposition. The new code is [MIT licensed](LICENSE). The paper, other original prose and verification reports are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Third-party notices](NOTICE.md) cover dependencies and prior work. No peer review, worldwide priority or first formalization is claimed.
