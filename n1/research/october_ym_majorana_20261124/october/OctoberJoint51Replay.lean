-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint50Replay
import OctoberHistoryBalance

open Lean OctoberRecovery in
run_cmd do
  let prior := include_str "october_joint50_verdict.txt"
  let mut pairs : List (Name × Name) := []
  for row in prior.splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed replacement in the 50-body verdict: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 50 do throwError "Expected the previous 50 theorem pairs"
  pairs := pairs.reverse ++ [(``OctoberRecovery.recovered_partition_eq, ``YM.RG.History.partition_eq)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
