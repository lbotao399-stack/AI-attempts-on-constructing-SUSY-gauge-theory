-- SPDX-License-Identifier: Apache-2.0
import OctoberKernelReplacement
import OctoberMaxwellScalar
import YM.Trace.FreeScalar
import YM.TraceExtension.Foundation.Constant

open Lean OctoberRecovery in
run_cmd do
  let pairs := [
    (``YM.OctoberReview.maxwell_total_wedge, ``YM.Trace.total_wedge),
    (``YM.OctoberReview.maxwell_curl_squares, ``YM.Trace.curl_squares),
    (``YM.OctoberReview.maxwell_wick_norm, ``YM.Trace.wick_norm)]
  KernelReplacement.replay pairs
  for (alternative, original) in pairs do
    logInfo m!"KERNEL_REPLACED {original} BY {alternative}"
