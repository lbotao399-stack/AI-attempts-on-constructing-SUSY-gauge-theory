-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint74Replay
import OctoberObservedCovariance

open Lean OctoberRecovery in
run_cmd do
  let mut pairs : List (Name × Name) := []
  for row in (include_str "october_joint74_verdict.txt").splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed prior theorem pair: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 74 do throwError "Expected 74 prior proof bodies"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_noise_channel, ``YM.RG.StepData.noise_channel),
    (``OctoberRecovery.recovered_channel, ``YM.RG.StepData.channel),
    (``OctoberRecovery.recovered_blocks_go, ``YM.RG.Calendar.blocks_go)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
