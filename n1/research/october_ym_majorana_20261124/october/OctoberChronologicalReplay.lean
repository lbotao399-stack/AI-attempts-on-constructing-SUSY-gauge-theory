-- SPDX-License-Identifier: Apache-2.0
import OctoberChronologicalTrace
import OctoberKernelReplacement

open OctoberRecovery in
run_cmd KernelReplacement.replay [(``Chronological.finite_lip, ``YM.Holder.finite_lip)]
