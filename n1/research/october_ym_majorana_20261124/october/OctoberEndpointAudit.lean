-- SPDX-License-Identifier: Apache-2.0
import OctoberSU2
import OPECheck
import CombinedAcceptance
import Lean

/- Compare all six closed types, then inspect the constants in the kernel
   types and proof terms. A module outside the reverse import closure of every
   watched declaration cannot use any of them. -/
namespace OctoberRecovery.Audit
open Lean Elab Command Meta

private def relevantModules (env : Environment) (watched : List Name) : Except String NameSet := do
  let mut modules : NameSet := {}
  for name in watched do
    let some idx := env.getModuleIdxFor? name | throw s!"Missing imported declaration {name}"
    modules := modules.insert env.header.modules[idx.toNat]!.module
  for h : idx in [:env.header.modules.size] do
    if env.header.moduleData[idx]!.imports.any (fun imp => modules.contains imp.module) then
      modules := modules.insert env.header.modules[idx].module
  -- Check closure explicitly, including in case the import order changes.
  for h : idx in [:env.header.modules.size] do
    if !modules.contains env.header.modules[idx].module &&
        env.header.moduleData[idx]!.imports.any (fun imp => modules.contains imp.module) then
      throw s!"Incomplete module traversal at {env.header.modules[idx].module}"
  return modules

private partial def dependencies (env : Environment) (modules : NameSet)
    (checked : Std.HashMap Name (List Name)) (seen : NameSet)
    : List Name → Except String NameSet
  | [] => pure seen
  | name :: todo => do
    if seen.contains name then return ← dependencies env modules checked seen todo
    let seen := seen.insert name
    if let some hits := checked[name]? then
      return ← dependencies env modules checked (hits.foldl (fun found hit => found.insert hit) seen) todo
    let some idx := env.getModuleIdxFor? name | throw s!"Missing module for {name}"
    if !modules.contains env.header.modules[idx.toNat]!.module then
      return ← dependencies env modules checked seen todo
    let some info := env.checked.get.find? name | throw s!"Missing declaration {name}"
    let next := info.getUsedConstantsAsSet.toList
    dependencies env modules checked seen (next ++ todo)

set_option maxHeartbeats 6000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := [(``OctoberRecovery.joint, ``YangMills.jointExistence),
    (``OctoberRecovery.combined, ``YMReview.Acceptance.combined_acceptance),
    (``OctoberRecovery.ope, ``YMReview.OPE.constructed),
    (``OctoberRecovery.su2_theory, ``YangMills.su2Theory)]
  let analytic := [(``OctoberRecovery.analytic_existence, ``YM.Nonperturbative.existence),
    (``OctoberRecovery.detailed_construction, ``YangMills.constructed)]
  let originals := (pairs ++ analytic).map Prod.snd ++ [``YM.Nonperturbative.continuum_with_position_tests,
    ``YM.Nonperturbative.continuum, ``YM.R2IGoals.fromFunded, ``YMReview.Acceptance.accepted_of_source,
    ``YM.Nonperturbative.contacts_on, ``YM.Independent.Core.of_receipts]
  let lower := [``OctoberRecovery.analytic_at_order, ``OctoberRecovery.funded_refinements,
    ``OctoberRecovery.select_wilson_run, ``YM.PertExtension.Running.extraction,
    ``YM.PhysicalNext.Repeat.Legato.Run.extractible17, ``YM.Extraction.Order.retained,
    ``YM.OPE.Nesting.uniform, ``OctoberRecovery.extracted_secants]
  let review := [``OctoberRecovery.accepted_from_source_witness, ``OctoberRecovery.finite_law_and_mass]
  let watched := originals ++ lower ++ review
  let .ok modules := relevantModules env watched | throwError "Invalid module closure"
  -- The six endpoints share long subproofs. Cache exactly the watched names reached
  -- in each such subproof, after running the same traversal against the same environment.
  let mut checked : Std.HashMap Name (List Name) := {}
  for name in [``OctoberRecovery.source_run_selection, ``OctoberRecovery.analytic_at_order,
      ``OctoberRecovery.accepted_from_source_witness, ``OctoberRecovery.from_construction_run,
      ``OctoberRecovery.public_with_contacts] do
    match dependencies env modules checked {} [name] with
    | .error msg => throwError "{msg}"
    | .ok deps => checked := checked.insert name (watched.filter deps.contains)
  for (recovered, original) in pairs ++ analytic do
    let r ← getConstInfo recovered
    let o ← getConstInfo original
    unless r.levelParams.length == o.levelParams.length do throwError "Universe arity mismatch at {recovered}"
    let expected := o.type.instantiateLevelParams o.levelParams (r.levelParams.map Level.param)
    unless r.type == expected || (← isDefEq r.type expected) do
      throwError "Different endpoint types for {recovered} and {original}"
    let required := lower ++ (if pairs.contains (recovered, original) then review else [])
    match dependencies env modules checked {} [recovered] with
    | .error msg => throwError "{msg}"
    | .ok deps =>
      for name in originals do
        if deps.contains name then throwError "{recovered} used higher endpoint or assembler {name}"
      for name in required do
        unless deps.contains name do throwError "{recovered} did not reach supplier {name}"
    logInfo m!"{recovered} matches {original}; reached {required.length} suppliers and bypassed {originals.length} endpoints and assemblers"
  match dependencies env modules checked {} [``YMReview.OPE.constructed] with
  | .error msg => throwError "{msg}"
  | .ok deps =>
    for name in [``YangMills.jointExistence, ``YangMills.constructed, ``YM.Nonperturbative.existence] do
      unless deps.contains name do throwError "Published positive control did not reach {name}"
  logInfo "Positive control found the original joint, construction and analytic existence theorems"

end OctoberRecovery.Audit
