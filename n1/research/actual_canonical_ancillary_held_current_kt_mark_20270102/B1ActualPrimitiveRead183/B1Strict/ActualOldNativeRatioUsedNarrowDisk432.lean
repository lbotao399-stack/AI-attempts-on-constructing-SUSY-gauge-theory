import ActualOldNativeRatioUsedParentCard432
import ActualOldNativeRatioNarrowDiskMomentBound432
/-! Exact one original complex Gaussian modulus for the physical used
endpoint roster. No arbitrary S fit or separate density. The generic
physical parent count also accepts the actual full component used roster
when its complete source registration supplies the parent support. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped ENNReal
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1UsedNarrowN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1UsedNarrowM:NeZero M.val:=⟨M.ne_zero⟩
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {I:Type}[DecidableEq I]

theorem actualOldNativeRatioUsedNarrowDisk432(hL:0<L)(hNM:N.val=L*M.val)(loc:I↪Col)(F:Finset (RatioLabel Col I))
    (β:ℂ)(x c ell:ℝ)(hx:0<x)(hell:1≤ell)(hdel:12≤ell^30)(hc:3*x/4≤c)(hdisk:‖β-(c:ℂ)‖≤3*x/ell^30)
    (Z B:ℝ≥0∞)
    (hZ:Z≤ENNReal.ofReal ((‖β‖/β.re)^(((actualOldNativeRatioUsedEndpoints432 N F).card:ℝ)/2))*B):
    Z≤ENNReal.ofReal (Real.exp (9*(12*(L:ℝ)^4)*((actualOldNativeRatioUsedCenters432 N M L loc F).card:ℝ)/ell^52))*B:=by
  let s:ℕ:=(actualOldNativeRatioUsedEndpoints432 N F).card
  let k:ℕ:=(actualOldNativeRatioUsedCenters432 N M L loc F).card
  have hcard0:(s:ℝ)≤12*(L:ℝ)^4*(k:ℝ):=by
    exact_mod_cast actualOldNativeRatioUsedEndpointsCard432 N M L hL hNM loc F
  have hpow:1≤ell^8:=one_le_pow₀ hell
  have hcard:(s:ℝ)≤(12*(L:ℝ)^4)*ell^8*(k:ℝ):=by
    calc
      _≤12*(L:ℝ)^4*(k:ℝ):=hcard0
      _≤_:=by
        have h0:=mul_le_mul_of_nonneg_left hpow (show 0≤12*(L:ℝ)^4 by positivity)
        have h1:=mul_le_mul_of_nonneg_right h0 (show 0≤(k:ℝ) by positivity)
        simpa only [mul_one] using h1
  exact actualOldNativeRatioNarrowDiskMomentBound432 β x c ell (12*(L:ℝ)^4) s k hx (by linarith) (by positivity) hdel hc hdisk hcard Z B hZ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioUsedNarrowDisk432
