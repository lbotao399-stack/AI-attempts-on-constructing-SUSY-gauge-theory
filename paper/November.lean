import Paper.Step02

/-! # Which November results does the proof actually use?

Follow constants in the proof terms as well as in the types. Stop at the Lean and
Mathlib dependencies. The axiom check below has no such stopping rule. -/
open Lean Elab Command

private def originModule (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)).getD .anonymous

private def proofInputs (env : Environment) (root : Name) : NameSet := Id.run do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let mod := originModule env n
    unless [`Paper, `YM, `GaugeFieldConstruction].contains mod.getRoot do continue
    seen := seen.insert n
    if let some info := env.find? n then
      todo := todo ++ info.getUsedConstantsAsSet.toList.toArray
  return seen

run_cmd do
  let env ← getEnv
  let inputs := proofInputs env `Paper.step02
  let mut modules : NameSet := {}
  for name in inputs.toList do
    let mod := originModule env name
    if mod.getRoot == `YM then modules := modules.insert mod
  for mod in modules.toList do
    IO.println s!"MODULE {mod}"
  for name in [`Paper.step02, `YM.CF.Lat.shiftNear, `YM.CF.Lat.band, `YM.CF.WilsonFrame.cross_bound,
               `YM.CF.WilsonFrame.gap, `YM.CF.WilsonFrame.bounded, `YM.CF.WilsonFrame.gw,
               `YM.CF.Lat.approximateLocal, `YM.CF.Lat.cost_approx, `YM.CF.Lat.locality] do
    unless inputs.contains name do throwError "missing proof input {name}"
    let axioms ← liftCoreM (collectAxioms name)
    for ax in axioms do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
    IO.println s!"CHECK {name} {originModule env name} {axioms.toList}"
