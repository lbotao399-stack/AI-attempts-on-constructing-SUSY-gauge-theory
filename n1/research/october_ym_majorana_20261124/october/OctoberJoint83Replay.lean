-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint79Replay
import OctoberPredictorTransport

open Lean OctoberRecovery in
run_cmd do
  let mut pairs : List (Name × Name) := []
  for row in (include_str "october_joint79_verdict.txt").splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed prior theorem pair: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 79 do throwError "Expected 79 prior proof bodies"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_predicts, ``YM.RG.Patch.predicts),
    (``OctoberRecovery.recovered_bond_gauge, ``YM.RG.Patch.bond_gauge),
    (``OctoberRecovery.recovered_bond_pull, ``YM.RG.Patch.bond_pull),
    (``OctoberRecovery.recovered_bond_inv, ``YM.RG.Patch.bond_inv)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
