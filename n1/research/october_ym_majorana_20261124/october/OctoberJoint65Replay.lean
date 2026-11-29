-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint55Replay
import OctoberTaggedKernel

open Lean OctoberRecovery in
run_cmd do
  let prior := include_str "october_joint55_verdict.txt"
  let mut pairs : List (Name × Name) := []
  for row in prior.splitOn "\n" do
    if row.startsWith "KERNEL_REPLACED " then
      let ["KERNEL_REPLACED", original, "BY", replacement] := row.splitOn " "
        | throwError "Malformed replacement in the 55-body verdict: {row}"
      pairs := (replacement.toName, original.toName) :: pairs
  unless pairs.length == 55 do throwError "Expected the previous 55 theorem pairs"
  pairs := pairs.reverse ++ [
    (``OctoberRecovery.recovered_penaltyWeight_cont, ``YM.RG.StepData.penaltyWeight_cont),
    (``OctoberRecovery.recovered_penaltyZ_pos, ``YM.RG.StepData.penaltyZ_pos),
    (``OctoberRecovery.recovered_frames_meas, ``YM.RG.StepData.frames_meas),
    (``OctoberRecovery.recovered_connector_meas, ``YM.RG.StepData.connector_meas),
    (``OctoberRecovery.recovered_prediction_meas, ``YM.RG.StepData.prediction_meas),
    (``OctoberRecovery.recovered_likelihood_meas, ``YM.RG.StepData.likelihood_meas),
    (``OctoberRecovery.recovered_likelihood_pos, ``YM.RG.StepData.likelihood_pos),
    (``OctoberRecovery.recovered_noise_cont, ``YM.RG.StepData.noise_cont),
    (``OctoberRecovery.recovered_noise_integrable, ``YM.RG.StepData.noise_integrable),
    (``OctoberRecovery.recovered_density_meas, ``YM.RG.StepData.density_meas)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
