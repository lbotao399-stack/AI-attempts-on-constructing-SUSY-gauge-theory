-- SPDX-License-Identifier: Apache-2.0
import OctoberRunAcceptanceInventory

open Lean OctoberRecovery
run_cmd do
  let pairs := RunAcceptance.allPairs
  unless pairs.length = 25 do throwError "Expected exactly 25 selected original bodies"
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
