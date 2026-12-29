import XuGap.ActualStationaryAPRelativeChart948

/-! Closed lifted scalar loops need a full side of winding, not a
half side. Same actual original source term and periodic curvature,
no comparison of independently regenerated coefficients. -/
noncomputable section
namespace XuGap.ActualStationaryAPClosedTail948
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAntiperiodicArithmetic948 XuGap.ActualStationaryAntiperiodicLift948
open XuGap.ActualStationaryAPOriginalSite948 XuGap.ActualStationaryAPSpinCocycle948
open XuGap.ActualStationaryReflectedEndpoint948 XuGap.ActualStationaryReflectedBandWidth948
local notation "PSite"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {n:ℕ} [NeZero n]

theorem physical_endpoint_zero (x:PSite n):physicalEndpoint x 0=x:=by
  unfold physicalEndpoint
  have h:turnA (0:Index)=0:=by funext i;by_cases hi:i=2 <;> simp [turnA,hi]
  rw [h,torusShift_zero,Equiv.symm_apply_apply]

theorem physical_closed_mismatch (x:PSite n) (r:Index) (he:physicalEndpoint x r=x) (hne:r≠0):
    n ≤ indexNatLength r:=by
  have h:=same_physical_endpoint x r 0 (he.trans (physical_endpoint_zero x).symm)
  have hzero:turnA (0:Index)=0:=by funext i;by_cases hi:i=2 <;> simp [turnA,hi]
  rw [hzero] at h
  have hne':turnA r≠0:=fun q=>hne ((Function.Involutive.injective turnA_twice) (q.trans hzero.symm))
  have hh:=closed_mismatch n (turnA r) (fun i=>by simpa using h i) hne'
  rwa [ap_length_turn] at hh

theorem physical_closed_phase_error (ap:Fin 4→Bool) (x:PSite n) (r:Index)
    (he:physicalEndpoint x r=x) (a b R:ℝ) (hab:b<a) (hR:(indexNatLength r:ℝ)≤R) (c:ℂ):
    ‖c*(originalAPSign ap x r-1)‖*Real.exp (b*R)≤
      2*Real.exp (-(a-b)*(n:ℝ))*(‖c‖*Real.exp (a*R)) := by
  by_cases h:originalAPSign ap x r=1
  · simp [h]
    positivity
  have hne:r≠0:=by intro e; subst r;exact h (apSign_zero ap (originalSite x))
  have hn:(n:ℝ)≤R:=(by exact_mod_cast physical_closed_mismatch x r he hne : (n:ℝ)≤(indexNatLength r:ℝ)).trans hR
  have hp:‖originalAPSign ap x r-1‖≤2:=by
    have h:=norm_sub_le (originalAPSign ap x r) (1:ℂ)
    unfold originalAPSign at h
    change ‖apSign ap (originalSite x) r-1‖≤2
    rwa [apSign_norm,norm_one,one_add_one_eq_two] at h
  rw [norm_mul]
  calc
    _≤‖c‖*2*Real.exp (b*R):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) (Real.exp_nonneg _)
    _≤2*Real.exp (-(a-b)*(n:ℝ))*(‖c‖*Real.exp (a*R)):=by
      rw [show 2*Real.exp (-(a-b)*(n:ℝ))*(‖c‖*Real.exp (a*R))=
        ‖c‖*2*Real.exp (-(a-b)*(n:ℝ)+a*R) by rw [Real.exp_add]; ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hn)]

end XuGap.ActualStationaryAPClosedTail948
end
#print axioms XuGap.ActualStationaryAPClosedTail948.physical_endpoint_zero
#print axioms XuGap.ActualStationaryAPClosedTail948.physical_closed_mismatch
#print axioms XuGap.ActualStationaryAPClosedTail948.physical_closed_phase_error
