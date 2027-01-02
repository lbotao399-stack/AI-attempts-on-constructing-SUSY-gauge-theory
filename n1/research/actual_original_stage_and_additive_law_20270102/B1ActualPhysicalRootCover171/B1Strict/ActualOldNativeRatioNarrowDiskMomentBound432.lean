import ActualPaperOriginalTrialDiskDensity432
import Mathlib.Data.ENNReal.Real
/-! Exact original narrow trial disk factor for the ONE actual used
Gaussian complex modulus, not per bond and not whole full volume.
The used-roster cardinal bound is explicit. -/
namespace Step17Source.Occupied.Marked
open Paper
open scoped ENNReal
noncomputable section
theorem actualOldNativeRatioNarrowDiskMomentBound432(β:ℂ)(x c ell C:ℝ)(I N:ℕ)
    (hx:0<x)(hell:0<ell)(hC:0≤C)(hdel:12≤ell^30)(hc:3*x/4≤c)(hdisk:‖β-(c:ℂ)‖≤3*x/ell^30)
    (hcard:(I:ℝ)≤C*ell^8*(N:ℝ))(Z B:ℝ≥0∞)
    (hZ:Z≤ENNReal.ofReal ((‖β‖/β.re)^((I:ℝ)/2))*B):
    Z≤ENNReal.ofReal (Real.exp (9*C*(N:ℝ)/ell^52))*B:=
  hZ.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Paper.actualPaperOriginalTrialDiskDensity432 β x c ell C I N hx hell hC hdel hc hdisk hcard)) B)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioNarrowDiskMomentBound432
