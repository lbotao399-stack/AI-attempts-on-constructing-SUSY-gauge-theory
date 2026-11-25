-- SPDX-License-Identifier: Apache-2.0
import SharpGramRoots
import YM.SharpGram.Measured
import Lean

namespace OctoberRecovery.Sharp.Audit
open Lean Elab Command Meta
def relevantModules (env : Environment) (watched : List Name) : Except String NameSet := do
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

partial def dependencies (env : Environment) (modules : NameSet) (seen : NameSet)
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


set_option maxHeartbeats 6000000 in
run_cmd liftTermElabM do
  let env ← getEnv
  let forbidden := [``YM.SharpGram.habitat, ``YM.SharpGram.inletFirst, ``YM.SharpGram.outletFirst,
    ``YM.SharpGram.common, ``YM.SharpGram.coordination, ``YM.SharpGram.attains,
    ``YM.SharpGram.basisTest, ``YM.SharpGram.access, ``YM.SharpGram.supplyUnit,
    ``YM.SharpGram.physicalRelease, ``YM.SharpGram.coreRead]
  let targets := [
    (``OctoberRecovery.Sharp.habitat, ``YM.SharpGram.habitat,
      [``YM.PhysicalNext.Repeat.Legato.uv_log, ``YM.UVExtension.Reports.useFull,
       ``YM.EveryPhase.all_characters, ``YM.SharpGram.Weak.smearsFromCoverage,
       ``YM.SharpGram.Weak.Portfolio.tune_grades, ``YM.SharpGram.Weak.Portfolio.aligned,
       ``YM.SharpGram.absorb, ``YM.SharpGram.Weak.Portfolio.entryUse, ``YM.SharpGram.Weak.Portfolio.departUse]),
    (``OctoberRecovery.Sharp.inlet, ``YM.SharpGram.inletFirst,
      [``YM.SharpGram.beforeFirst, ``YM.SharpGram.quota_unit, ``YM.SharpGram.quota_smul,
       ``OctoberRecovery.Sharp.inlet_fixed]),
    (``OctoberRecovery.Sharp.outlet, ``YM.SharpGram.outletFirst,
      [``YM.SharpGram.reference, ``YM.SharpGram.referenceCore, ``YM.SharpGram.coreQuota_le])]
  let required := targets.flatMap fun t => t.2.2
  let .ok modules := relevantModules env (forbidden ++ required)
    | throwError "Invalid watched-module closure"
  for (rebuilt, original, needed) in targets do
    let r ← getConstInfo rebuilt
    let o ← getConstInfo original
    unless r.levelParams.length == o.levelParams.length do throwError "Universe arity mismatch at {rebuilt}"
    let expected := o.type.instantiateLevelParams o.levelParams (r.levelParams.map Level.param)
    unless r.type == expected || (← isDefEq r.type expected) do
      throwError "Different declaration types for {rebuilt} and {original}"
    let .ok deps := dependencies env modules {} [rebuilt] | throwError "Invalid dependency search"
    for n in forbidden do
      if deps.contains n then throwError "{rebuilt} reaches the bypassed declaration {n}"
    for n in needed do
      unless deps.contains n do throwError "{rebuilt} lacks required lower supplier {n}"
    logInfo m!"{rebuilt} matches {original}; bypassed {forbidden.length} declarations and reached {needed.length} required suppliers"
  let .ok positive := dependencies env modules {} [``YM.SharpGram.habitat]
    | throwError "Positive-control traversal failed"
  for n in [``YM.SharpGram.common, ``YM.SharpGram.coordination, ``YM.SharpGram.attains,
            ``YM.SharpGram.access, ``YM.SharpGram.basisTest] do
    unless positive.contains n do throwError "Positive control missed {n}"
  logInfo "Positive control found the five original assembly calls"
end OctoberRecovery.Sharp.Audit
