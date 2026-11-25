-- SPDX-License-Identifier: Apache-2.0
import OctoberKernelReplacement
import OctoberBareGhostVertex

open OctoberRecovery in
run_cmd KernelReplacement.replay [(``Stationary.ghostPing, ``YM.Stationary.ghostPing)]
