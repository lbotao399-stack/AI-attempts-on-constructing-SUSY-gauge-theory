import Lean
import XuGap.ContinuumGap

/-!
# Inspect the local constant dependencies of the conditional theorem

Run separately after `lake build XuGap` with the pinned Lean release.
This read-only query is outside the proof modules and the scorer.
It records local nodes by their defining module. Edges go from each
declaration to a used constant in its type or its remaining body,
including generated declarations and inductive constructors. It uses
the same checked environment traversal as the compiler's axiom query.
-/
open Lean

namespace ContinuumDependencies

def localModule (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let mod := env.header.moduleNames[idx.toNat]!
  guard ((`XuGap).isPrefixOf mod || mod == `MassGapBootstrap || mod == `ChiralRootDescent)
  return mod

#eval show CoreM Unit from do
  let env ← getEnv
  let (_, s) := ((CollectAxioms.collect ``XuGap.MultipletChart.gap_from_continuum).run env).run {}
  let mut lines : Array String := #[]
  for n in s.axioms do lines := lines.push s!"AXIOM\t{n}"
  for n in s.visited.toList do
    let some m := localModule env n | continue
    let some c := env.checked.get.find? n | throwError "missing declaration {n}"
    let t := c.type.getUsedConstantsAsSet
    lines := lines.push s!"NODE\t{m}\t{n}"
    for a in c.getUsedConstantsAsSet.toList do
      if (localModule env a).isSome && n != a then
        let tag := if t.contains a then "TYPE" else "BODY"
        lines := lines.push s!"{tag}\t{n}\t{a}"
  IO.println (String.intercalate "\n" lines.toList)

end ContinuumDependencies
