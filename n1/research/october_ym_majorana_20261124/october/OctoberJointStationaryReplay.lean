-- SPDX-License-Identifier: Apache-2.0
import OctoberKernelReplacement
import OctoberStationaryAncestry

open OctoberRecovery in
run_cmd KernelReplacement.replay (AdvertisedRoots.pairs ++ AdvertisedRoots.committee ++ StationaryAncestry.lower)
