import Lean
import MultiplierTests

/-! Read-only client. Run after the proof modules have been compiled. -/
open Lean
namespace Query

#eval show CoreM Unit from do
  let env ← getEnv
  let wanted : List (Name × Name × Bool) := [
    (`SummableTests, `E07.Review.assigned_sup, true),
    (`SummableTests, `E07.Review.common_to_assigned, true),
    (`AssignmentLimit, `E07.Review.linear_to_assigned, true),
    (`AssignmentLimit, `E07.Review.assigned_limit, true),
    (`DyadicWeights, `E07.Review.freq, false),
    (`DyadicWeights, `E07.Review.cost, false),
    (`DyadicWeights, `E07.Review.dyadic_cost, true),
    (`SharpTests, `E07.Review.envelope, false),
    (`SharpTests, `E07.Review.test_cost, true),
    (`SharpTests, `E07.Review.summable_tests, true),
    (`SharpTests, `E07.Review.tests_total, true),
    (`SharpTests, `E07.Review.smooth_assignment, true),
    (`SharpTests, `E07.Review.smooth_assignment_limit, true),
    (`MultiplierTests, `E07.Review.multiplier_assignment, true)]
  let localNames := [`SummableTests, `AssignmentLimit, `DyadicWeights, `SharpTests, `MultiplierTests]
  let mut thms := 0
  let mut defs := 0
  for (expected, n, kind) in wanted do
    let some ci := env.find? n | throwError "missing declaration {n}"
    if kind then
      unless ci.isTheorem do throwError "expected theorem {n}"
      thms := thms + 1
    else
      unless ci.isDefinition do throwError "expected definition {n}"
      defs := defs + 1
    let some idx := env.getModuleIdxFor? n | throwError "missing owner {n}"
    let m := env.header.moduleNames[idx.toNat]!
    unless m == expected do throwError "wrong owner {n}: {m}"
    let (_, state) := ((CollectAxioms.collect n).run env).run {}
    for ax in state.axioms do
      unless ([`propext, `Classical.choice, `Quot.sound] : List Name).contains ax do
        throwError "unexpected axiom {n}: {ax}"
    let label := if kind then "THEOREM" else "DEFINITION"
    IO.println s!"{label}\t{m}\t{n}\t{state.visited.size}\t{state.axioms}"
    for k in state.visited.toList do
      if k == n then continue
      if let some i := env.getModuleIdxFor? k then
        let owner := env.header.moduleNames[i.toNat]!
        if localNames.contains owner then
          IO.println s!"USES\t{n}\t{k}"
    if n == `E07.Review.assigned_limit then
      unless state.visited.contains `E07.Review.assigned_sup do
        throwError "missing dependency E07.Review.assigned_sup"
    if n == `E07.Review.smooth_assignment_limit then
      unless state.visited.contains `E07.Review.dyadic_cost do
        throwError "missing dependency E07.Review.dyadic_cost"
    if n == `E07.Review.smooth_assignment then
      unless state.visited.contains `E07.Review.linear_to_assigned do
        throwError "missing dependency E07.Review.linear_to_assigned"
    if n == `E07.Review.multiplier_assignment then
      unless state.visited.contains `E07.Review.dyadic_cost do
        throwError "missing dependency E07.Review.dyadic_cost"
  unless thms == 11 && defs == 3 do throwError "incomplete selection"
end Query
