-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint44Replay
import OctoberMarkedPushIntegral

open Lean OctoberRecovery in
run_cmd do
  let prior := include_str "october_joint44_verdict.txt"
  let mut pairs : List (Name × Name) := []
  for row in prior.splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed replacement in the 44-body verdict: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 44 do throwError "Expected the previous 44 theorem pairs"
  pairs := pairs.reverse ++ [(``OctoberRecovery.recovered_push_integral, ``YM.RG.StepData.push_integral)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
