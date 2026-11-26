-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint39Replay
import OctoberDyadicHeatContraction

open Lean OctoberRecovery in
run_cmd do
  let prior := include_str "october_joint39_verdict.txt"
  let mut pairs : List (Name × Name) := []
  for row in prior.splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed replacement in the 39-body verdict: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 39 do throwError "Expected the previous 39 theorem pairs"
  pairs := pairs.reverse ++ [(``YM.OctoberReview.dyadic_contract, ``YM.OS.contract)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
