-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint87Replay
import OctoberAxialRootWindow

open Lean OctoberRecovery in
run_cmd do
  let mut pairs : List (Name × Name) := []
  for row in (include_str "october_joint87_verdict.txt").splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed prior theorem pair: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 87 do throwError "Expected 87 prior proof bodies"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_window_le, ``YM.Axial.window_le),
    (``OctoberRecovery.recovered_total_slab, ``YM.Axial.total_slab)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
