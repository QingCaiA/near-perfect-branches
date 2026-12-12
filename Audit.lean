import Lean
import Branches

open Lean

/- Diagnostic only. This file is not imported by the proof library. -/
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  let mut extra := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if !(m.getRoot == `Branches || m.getRoot == `Near) then continue
    let block := env.header.moduleData[i]!
    modules := modules + 1
    IO.println s!"Checking {m} ({block.constants.size})"
    for decl in block.constants do
      if decl.isPartial || decl.isUnsafe then throwError "Rejected {decl.name}"
      if decl matches .axiomInfo _ then throwError "Axiom {decl.name} introduced by {m}"
      let ax ← collectAxioms decl.name
      for x in ax do
        if x != `propext && x != `Quot.sound && x != `Classical.choice then
          throwError "Rejected dependency {x} for {decl.name}"
      IO.println s!"{decl.name} -> {ax.toList}"
      decls := decls + 1
      if decl matches .thmInfo _ then proofs := proofs + 1
      if m.getRoot == `Branches then extra := extra + 1
  IO.println s!"PASS modules={modules} declarations={decls} theorems={proofs} newDeclarations={extra}"
