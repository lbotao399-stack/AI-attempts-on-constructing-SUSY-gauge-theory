-- SPDX-License-Identifier: Apache-2.0
import OctoberKernelReplacement
import OctoberDeterminantChannels
import OctoberStationaryConstruction

open OctoberRecovery in
run_cmd KernelReplacement.replay [
  (``Stationary.haloRate, ``YM.Stationary.haloRate),
  (``Stationary.momentum_pole, ``YM.Stationary.poleSpin),
  (``Stationary.pouring, ``YM.Stationary.pouring)]
