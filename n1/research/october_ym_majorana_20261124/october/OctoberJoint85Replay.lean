-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint83Replay
import OctoberAxialFallback

open Lean OctoberRecovery in
run_cmd do
  let mut pairs : List (Name × Name) := []
  for row in (include_str "october_joint83_verdict.txt").splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed prior theorem pair: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 83 do throwError "Expected 83 prior proof bodies"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_eligible, ``YM.Axial.eligible),
    (``OctoberRecovery.recovered_viable, ``YM.Axial.viable)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
