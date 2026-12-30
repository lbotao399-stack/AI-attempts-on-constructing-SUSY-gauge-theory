import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace OriginalActualPrincipalFilter
open Real
noncomputable section

def centeredBoxRatio (M : ℕ) (q : ℝ) : ℝ :=
  if Real.sin (q/2)=0 then 1
  else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

theorem actualBox_even (M:ℕ)(q:ℝ):
    centeredBoxRatio M (-q)=centeredBoxRatio M q:=by
  unfold centeredBoxRatio
  rw [show -q/2= -(q/2) by ring,Real.sin_neg]
  by_cases h:Real.sin (q/2)=0
  · simp [h]
  · rw [if_neg (neg_ne_zero.mpr h),if_neg h]
    rw [show (M:ℝ)*(-q)/2= -((M:ℝ)*q/2) by ring,Real.sin_neg]
    ring

theorem actualPrincipalBox_lower (M:ℕ)(hM:0<M)(q:ℝ)
    (hq:0≤q)(hp:(M:ℝ)*q/2≤Real.pi/2):
    2/Real.pi≤centeredBoxRatio M q:=by
  have hm:(M:ℝ)≥1:=by exact_mod_cast hM
  by_cases h0:q=0
  · have hpi:2≤Real.pi:=Real.two_le_pi
    simp [h0,centeredBoxRatio]
    exact (div_le_iff₀ Real.pi_pos).2 (by linarith)
  · have hq':0<q:=lt_of_le_of_ne hq (Ne.symm h0)
    have hy:0<(M:ℝ)*q/2:=by positivity
    have hs:0<Real.sin (q/2):=Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    unfold centeredBoxRatio
    rw [if_neg hs.ne']
    apply (le_div_iff₀ (by positivity)).2
    have hd:(M:ℝ)*Real.sin (q/2)≤(M:ℝ)*q/2:=by
      nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le (show 0≤q/2 by positivity)) (by positivity : 0≤(M:ℝ))]
    exact le_trans (mul_le_mul_of_nonneg_left hd (by positivity)) (Real.mul_le_sin hy.le hp)

theorem actualPrincipalBox_quadratic (M:ℕ)(hM:0<M)(q:ℝ)
    (hq:0≤q)(hp:(M:ℝ)*q/2≤Real.pi/2):
    1-((M:ℝ)*q/2)^2/6≤centeredBoxRatio M q:=by
  have hm:(M:ℝ)≥1:=by exact_mod_cast hM
  by_cases h0:q=0
  · simp [h0,centeredBoxRatio]
  · have hq':0<q:=lt_of_le_of_ne hq (Ne.symm h0)
    have hy:0<(M:ℝ)*q/2:=by positivity
    have hs:0<Real.sin (q/2):=Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])
    unfold centeredBoxRatio
    rw [if_neg hs.ne']
    apply (le_div_iff₀ (by positivity)).2
    have hd:(M:ℝ)*Real.sin (q/2)≤(M:ℝ)*q/2:=by
      nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le (show 0≤q/2 by positivity)) (by positivity : 0≤(M:ℝ))]
    have hcoef:0≤1-((M:ℝ)*q/2)^2/6:=by
      have hylt:(M:ℝ)*q/2≤2:=by linarith [Real.pi_lt_four]
      nlinarith [sq_nonneg ((M:ℝ)*q/2),
        mul_nonneg (sub_nonneg.mpr hylt) (show 0≤2+(M:ℝ)*q/2 by positivity)]
    calc
      _≤(1-((M:ℝ)*q/2)^2/6)*((M:ℝ)*q/2):=mul_le_mul_of_nonneg_left hd hcoef
      _=(M:ℝ)*q/2-((M:ℝ)*q/2)^3/6:=by ring
      _≤_:=Real.sin_ge_sub_cube hy.le

end
end OriginalActualPrincipalFilter
#print axioms OriginalActualPrincipalFilter.actualBox_even
#print axioms OriginalActualPrincipalFilter.actualPrincipalBox_lower
#print axioms OriginalActualPrincipalFilter.actualPrincipalBox_quadratic
