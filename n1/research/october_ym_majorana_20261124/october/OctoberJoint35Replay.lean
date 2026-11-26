-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint32Replay
import OctoberInverseTrialUniqueness
import OctoberRallyPicard

open Lean OctoberRecovery in
run_cmd do
  let pairs := RunAcceptance.allPairs ++ HaarReplay.pairs ++ [
    (``Chronological.finite_lip, ``YM.Holder.finite_lip),
    (``YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse.track, ``YM.PhysicalNext.Repeat.Muse.Contest.track),
    (``YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse.one, ``YM.PhysicalNext.Repeat.Muse.Contest.one),
    (``YM.FullVolume.Amp.Rally.OctoberInverse.payable, ``YM.FullVolume.Amp.Rally.payable)]
  unless pairs.length = 35 do throwError "Expected 35 original theorems"
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
