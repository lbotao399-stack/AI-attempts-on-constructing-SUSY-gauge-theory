import ChargeLimit.CubicMixed

/-! An energy test at a rescaled trial direction gains one full power in L² for the optimizer. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

namespace Modulus
variable {L : Bounds c} (P : Modulus L) {A : Tree.Links N}

lemma stable (hr : r ≤ P.width) (hs : |s| ≤ r) (hx : ‖X‖ ≤ r) (hz : Free Z)
    (ho : hessian (action c 0) 0 Y Z = 0)
    (hn : hessian (action c s) X Y Z + hessian (action c s) X Z Z = 0) :
    sq Z ≤ (768*P.K*r)^2 * sq Y := by
  have hl := L.lower (hs.trans (P.within hr)) (hx.trans (P.within hr)) hz
  rcases ((abs_nonneg s).trans hs).eq_or_lt with he|hp
  · subst r
    obtain rfl := abs_nonpos_iff.mp hs
    obtain rfl := norm_le_zero_iff.mp hx
    rw [ho,zero_add] at hn
    rw [hn,mul_zero] at hl
    exact hl.trans (mul_nonneg (sq_nonneg _) (nonneg Y))
  let u := 768*P.K*r
  have hu : 0 < u := by have := P.large; unfold u; positivity
  have hd := P.mixed_drift hr hs hx (u • Y) Z
  rw [map_smul,map_smul,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,ho,mul_zero,sub_zero,
    abs_mul,abs_of_pos hu,sq_smul] at hd
  have he : hessian (action c s) X Z Z ≤ |hessian (action c s) X Y Z| := by
    linarith only [hn,neg_le_abs (hessian (action c s) X Y Z)]
  have hi : 2*(u * (sq Z/128)) ≤ 6*P.K*r * (u^2*sq Y + sq Z) := by
    refine le_trans ?_ hd
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show sq Z/128 ≤ _ by linarith only [hl,he]) hu.le) (by norm_num)
  have h : 0 < 6*P.K*r := mul_pos (mul_pos (by norm_num) P.large) hp
  apply le_of_mul_le_mul_left _ h
  unfold u at hi
  linarith only [hi]

end Modulus

end Bounds

end ChargeLimit.Chart
