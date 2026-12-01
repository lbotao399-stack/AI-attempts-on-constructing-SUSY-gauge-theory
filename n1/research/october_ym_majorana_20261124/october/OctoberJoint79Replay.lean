-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint77Replay
import OctoberTagFactors

open Lean OctoberRecovery in
run_cmd do
  let mut pairs : List (Name × Name) := []
  for row in (include_str "october_joint77_verdict.txt").splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed prior theorem pair: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 77 do throwError "Expected 77 prior proof bodies"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_prediction_channel, ``YM.RG.StepData.prediction_channel),
    (``OctoberRecovery.recovered_mass_channel, ``YM.RG.StepData.mass_channel)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
