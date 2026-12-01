-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint86Replay
import OctoberAxialFaceSlide

open Lean OctoberRecovery in
run_cmd do
  let mut pairs : List (Name × Name) := []
  for row in (include_str "october_joint86_verdict.txt").splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed prior theorem pair: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 86 do throwError "Expected 86 prior proof bodies"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_slide_le, ``YM.Axial.slide_le)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
