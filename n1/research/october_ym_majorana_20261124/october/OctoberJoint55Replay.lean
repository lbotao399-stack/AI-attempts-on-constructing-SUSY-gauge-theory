-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint51Replay
import OctoberOutputComparison

open Lean OctoberRecovery in
run_cmd do
  let prior := include_str "october_joint51_verdict.txt"
  let mut pairs : List (Name × Name) := []
  for row in prior.splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed replacement in the 51-body verdict: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 51 do throwError "Expected the previous 51 theorem pairs"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_density_positive, ``YM.RG.StepData.density_positive),
    (``OctoberRecovery.recovered_density_integrable, ``YM.RG.StepData.density_integrable),
    (``OctoberRecovery.recovered_step_kernel, ``YM.RG.StepData.isKernel),
    (``OctoberRecovery.recovered_transition_mass, ``YM.RG.Levels.transition_mass)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
