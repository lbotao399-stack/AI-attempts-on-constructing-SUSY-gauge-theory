-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint89Replay
import OctoberAxialRouteFibers

open Lean OctoberRecovery in
run_cmd do
  let mut pairs : List (Name × Name) := []
  for row in (include_str "october_joint89_verdict.txt").splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed prior theorem pair: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 89 do throwError "Expected 89 prior proof bodies"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_axisRoute_end, ``YM.Lattice.axisRoute_end),
    (``OctoberRecovery.recovered_route_end, ``YM.Lattice.route_end),
    (``OctoberRecovery.recovered_axial_endpoint, ``YM.Axial.endpoint),
    (``OctoberRecovery.recovered_vertical, ``YM.Axial.vertical)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
