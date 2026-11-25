-- SPDX-License-Identifier: Apache-2.0
import OctoberEndpoints
import OPECheck
import Lean

/- Compare all three closed types, then inspect the constants in the kernel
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

private partial def dependencies (env : Environment) (modules : NameSet) (seen : NameSet)
    : List Name → Except String NameSet
  | [] => pure seen
  | name :: todo => do
    if seen.contains name then return ← dependencies env modules seen todo
    let seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | throw s!"Missing module for {name}"
    if !modules.contains env.header.modules[idx.toNat]!.module then
      return ← dependencies env modules seen todo
    let some info := env.checked.get.find? name | throw s!"Missing declaration {name}"
    let next := info.getUsedConstantsAsSet.toList
    dependencies env modules seen (next ++ todo)

run_cmd liftTermElabM do
  let env ← getEnv
  let pairs := [(``OctoberRecovery.joint, ``YangMills.jointExistence),
    (``OctoberRecovery.combined, ``YMReview.Acceptance.combined_acceptance),
    (``OctoberRecovery.ope, ``YMReview.OPE.constructed)]
  let originals := pairs.map Prod.snd ++ [``YangMills.constructed, ``YM.Nonperturbative.existence,
    ``YM.Nonperturbative.continuum_with_position_tests, ``YM.Nonperturbative.continuum]
  let required := [``YM.Independent.constructionRun, ``YM.R2IGoals.fromFunded,
    ``YMReview.Acceptance.accepted_of_source, ``OctoberRecovery.extracted_secants]
  let .ok modules := relevantModules env (originals ++ required) | throwError "Invalid module closure"
  for (recovered, original) in pairs do
    unless ← isDefEq (← getConstInfo recovered).type (← getConstInfo original).type do
      throwError "Different endpoint types for {recovered} and {original}"
    match dependencies env modules {} [recovered] with
    | .error msg => throwError "{msg}"
    | .ok deps =>
      for name in originals do
        if deps.contains name then throwError "{recovered} used higher endpoint {name}"
      for name in required do
        unless deps.contains name do throwError "{recovered} did not reach supplier {name}"
    logInfo m!"{recovered} matches {original}; found all four suppliers and none of the seven higher endpoints"
  match dependencies env modules {} [``YMReview.OPE.constructed] with
  | .error msg => throwError "{msg}"
  | .ok deps =>
    for name in [``YangMills.jointExistence, ``YangMills.constructed, ``YM.Nonperturbative.existence] do
      unless deps.contains name do throwError "Published positive control did not reach {name}"
  logInfo "Positive control found the original joint, construction and analytic existence theorems"

end OctoberRecovery.Audit
