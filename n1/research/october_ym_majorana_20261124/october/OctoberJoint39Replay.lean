-- SPDX-License-Identifier: Apache-2.0
import OctoberJoint38Replay
import OctoberSupportPrice

open Lean OctoberRecovery in
run_cmd do
  let pairs := RunAcceptance.allPairs ++ HaarReplay.pairs ++ [
    (``Chronological.finite_lip, ``YM.Holder.finite_lip),
    (``YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse.track, ``YM.PhysicalNext.Repeat.Muse.Contest.track),
    (``YM.PhysicalNext.Repeat.Muse.Contest.OctoberInverse.one, ``YM.PhysicalNext.Repeat.Muse.Contest.one),
    (``YM.FullVolume.Amp.Rally.OctoberInverse.payable, ``YM.FullVolume.Amp.Rally.payable),
    (``YM.PhysicalNext.Repeat.Rain.OctoberRecovery.interval_offering, ``YM.PhysicalNext.Repeat.Rain.glazing),
    (``YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.cashier, ``YM.PhysicalNext.Repeat.Meadow.cashier),
    (``YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.limits, ``YM.PhysicalNext.Repeat.Meadow.limits),
    (``YM.PhysicalNext.Repeat.Meadow.OctoberRecovery.exceeded, ``YM.PhysicalNext.Repeat.Meadow.exceeded)]
  unless pairs.length = 39 do throwError "Expected 39 original theorems"
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
