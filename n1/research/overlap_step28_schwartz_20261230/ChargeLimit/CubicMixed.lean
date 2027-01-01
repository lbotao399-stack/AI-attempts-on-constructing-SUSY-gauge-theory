import ChargeLimit.CubicHessian

/-! Mixed variation of the true Hessian with the two argument masses kept separate. -/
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

lemma mixed_drift (hr : r ≤ P.width) (hs : |s| ≤ r) (hx : ‖X‖ ≤ r) (Y Z : Field N) :
    2 * |hessian (action c s) X Y Z - hessian (action c 0) 0 Y Z| ≤
      6*P.K*r * (sq Y + sq Z) := by
  have h := P.within hr
  have ht := mul_nonneg P.large.le ((norm_nonneg X).trans hx)
  rw [(L.ready (hs.trans h) (hx.trans h)).second,
    (L.ready L.zero_le L.origin).second,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  calc
    _ ≤ (P.K*r) * ((∑ p ∈ faces N, ‖here p Y‖^2) + ∑ p ∈ faces N, ‖here p Z‖^2) := by
      rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p _
      have hz := window_le p hs hx
      have he := (P.drift _ (hz.trans (hr.trans (min_le_left _ _)))).trans
        (mul_le_mul_of_nonneg_left hz P.large.le)
      have ha : |hessian (atom c) (window p s X) (here p Y) (here p Z) -
          hessian (atom c) (window p 0 (0:Field N)) (here p Y) (here p Z)| ≤
          P.K*r * ‖here p Y‖ * ‖here p Z‖ :=
        (mixed (hessian (atom c) (window p s X) - hessian (atom c) 0)
          (here p Y) (here p Z)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _))
      linarith only [ha,mul_nonneg ht (sq_nonneg (‖here p Y‖ - ‖here p Z‖))]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (add_le_add (incidence Y) (incidence Z)) ht]

end Modulus

end Bounds

end ChargeLimit.Chart
