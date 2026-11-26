-- SPDX-License-Identifier: Apache-2.0
import OctoberRunAcceptanceInventory
import OctoberHaarReplay
import OctoberChronologicalTrace

open Lean OctoberRecovery in
run_cmd do
  let pairs := RunAcceptance.allPairs ++ HaarReplay.pairs ++
    [(``Chronological.finite_lip, ``YM.Holder.finite_lip)]
  unless pairs.length = 32 do throwError "Expected 32 original theorems"
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
