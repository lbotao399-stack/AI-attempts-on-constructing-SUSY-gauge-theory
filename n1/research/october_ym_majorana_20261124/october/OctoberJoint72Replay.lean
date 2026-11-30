-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint69Replay
import OctoberClosedCutoffs

open Lean OctoberRecovery in
run_cmd do
  let mut pairs : List (Name × Name) := []
  for row in (include_str "october_joint69_verdict.txt").splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed prior theorem pair: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 69 do throwError "Expected 69 prior proof bodies"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_weighted_unique, ``YM.Branch.weighted_unique),
    (``OctoberRecovery.recovered_frame_unique, ``YM.RG.frame_unique),
    (``OctoberRecovery.recovered_predictor_unique, ``YM.RG.predictor_unique)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
