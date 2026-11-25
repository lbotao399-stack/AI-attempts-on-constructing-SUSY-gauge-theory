-- SPDX-License-Identifier: Apache-2.0
import OctoberKernelReplacement
import OctoberAdvertisedRootsAudit

open OctoberRecovery in
run_cmd KernelReplacement.replay (AdvertisedRoots.pairs ++ AdvertisedRoots.committee)
