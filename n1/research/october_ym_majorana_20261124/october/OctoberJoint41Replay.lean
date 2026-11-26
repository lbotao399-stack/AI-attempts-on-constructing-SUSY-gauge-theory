-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint40Replay
import OctoberKernelPriceBound

open Lean OctoberRecovery in
run_cmd do
  let prior := include_str "october_joint40_verdict.txt"
  let mut pairs : List (Name × Name) := []
  for row in prior.splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed replacement in the 40-body verdict: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 40 do throwError "Expected the previous 40 theorem pairs"
  pairs := pairs.reverse ++ [(``OctoberRecovery.kernel_price_bound, ``YM.RG.StepData.density_bound)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
