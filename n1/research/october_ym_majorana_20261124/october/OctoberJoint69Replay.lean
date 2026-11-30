-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint67Replay
import OctoberPatchReadouts

open Lean OctoberRecovery in
run_cmd do
  let mut pairs : List (Name × Name) := []
  for row in (include_str "october_joint67_verdict.txt").splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed prior theorem pair: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 67 do throwError "Expected 67 prior proof bodies"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_frameMass_sum, ``YM.RG.Patch.frameMass_sum),
    (``OctoberRecovery.recovered_predictorMass_sum, ``YM.RG.Patch.predictorMass_sum)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
