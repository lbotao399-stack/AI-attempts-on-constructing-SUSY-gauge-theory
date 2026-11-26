-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint46Replay
import OctoberPushAlgebra

open Lean OctoberRecovery in
run_cmd do
  let prior := include_str "october_joint46_verdict.txt"
  let mut pairs : List (Name × Name) := []
  for row in prior.splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed replacement in the 46-body verdict: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 46 do throwError "Expected the previous 46 theorem pairs"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_push_slice, ``YM.RG.StepData.push_slice),
    (``OctoberRecovery.recovered_push_integrable, ``YM.RG.StepData.push_integrable),
    (``OctoberRecovery.recovered_push_add, ``YM.RG.StepData.push_add),
    (``OctoberRecovery.recovered_push_smul, ``YM.RG.StepData.push_smul)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
