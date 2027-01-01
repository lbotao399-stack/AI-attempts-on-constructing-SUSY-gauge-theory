import ChargeLimit.CubicAtom

/-! The Hessian modulus of a single square transfers to an extensive diagonal by bounded incidence. -/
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

theorem diagonal (hr : r ≤ P.radius) (hs : |s| ≤ r) (hx : ‖X‖ ≤ r) (Y : Field N) :
    |diag (action c s) X Y - Tree.kinetic (links Y) / 2| ≤ 6*P.K*r * sq Y := by
  have h := hr.trans P.le
  rw [← flat L.valid Y,diag,diag,(L.ready (hs.trans h) (hx.trans h)).second,
    (L.ready L.zero_le L.origin).second,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ faces N, (P.K*r) * ‖here p Y‖^2 := by
      apply Finset.sum_le_sum
      intro p _
      have hz := window_le p hs hx
      have he := (P.drift _ (hz.trans hr)).trans (mul_le_mul_of_nonneg_left hz P.large.le)
      rw [pow_two,← mul_assoc]
      exact (mixed (hessian (atom c) (window p s X) - hessian (atom c) 0)
        (here p Y) (here p Y)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hp := mul_nonneg P.large.le ((norm_nonneg X).trans hx)
      exact (mul_le_mul_of_nonneg_left (incidence Y) hp).trans (le_of_eq (by ring))

end Modulus

end Bounds

end ChargeLimit.Chart
