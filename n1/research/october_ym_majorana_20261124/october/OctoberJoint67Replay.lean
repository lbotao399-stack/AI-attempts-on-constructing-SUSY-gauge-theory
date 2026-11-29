-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint65Replay
import OctoberRepresentedSources

open Lean OctoberRecovery in
run_cmd do
  let prior := include_str "october_joint65_verdict.txt"
  let mut pairs : List (Name × Name) := []
  for row in prior.splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed replacement in the 65-body verdict: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 65 do throwError "Expected the previous 65 theorem pairs"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_exponentEnv, ``YM.RG.Rep.exponentEnv),
    (``OctoberRecovery.recovered_envelope, ``YM.RG.Rep.envelope)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
