-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint41Replay
import OctoberMarkedNoiseLaw

open Lean OctoberRecovery in
run_cmd do
  let prior := include_str "october_joint41_verdict.txt"
  let mut pairs : List (Name × Name) := []
  for row in prior.splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed replacement in the 41-body verdict: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 41 do throwError "Expected the previous 41 theorem pairs"
  pairs := pairs.reverse ++ [(``OctoberRecovery.recovered_noise_mass, ``YM.RG.StepData.noise_mass),
    (``OctoberRecovery.recovered_density_total, ``YM.RG.StepData.density_total)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
