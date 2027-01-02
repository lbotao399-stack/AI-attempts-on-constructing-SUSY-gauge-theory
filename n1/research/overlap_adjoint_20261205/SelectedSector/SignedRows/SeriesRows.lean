import SignedRows.RelativeProduct
import SignedRows.ProjectedSeries

/-! The row uses the seed on the left. The column uses the positive identity with the last defect on the right. Both pertain to one expansion. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {α q d : ℝ}
  {l : I → ℝ} {r : J → ℝ} {E : Paths Ω α J J}
  (h : weighted E.price r r q) (lt : q < 1)

variable {W : Paths Ω α I J} {u v : ℝ}
  (w : weighted W.price l r d) (sw : relativeBoth W.price l r u)
  (se : relativeRows E.price.transpose r v)

include w in
theorem series_weight : weighted (W.mul (seriesPaths h lt)).price l r (d*(1-q)⁻¹) := by
  rw [Paths.mul_price]
  exact w.product (series_cost h lt)

include w sw se in
theorem series_both (hu : 0 ≤ u) (hv : 0 ≤ v) :
    relativeBoth (W.mul (seriesPaths h lt)).price l r
      (u*(1-q)⁻¹ + d*(1-q)⁻¹*v) := by
  have hn := (series_cost h lt).pos
  have hd := mul_nonneg w.pos hn
  have he := mul_nonneg hd hv
  have ha : u ≤ u * (1-q)⁻¹ :=
    le_mul_of_one_le_right hu (one_le_inv₀ (sub_pos.mpr lt) |>.mpr (sub_le_self _ h.pos))
  have rec' : (W.mul (seriesPaths h lt)).price =
      W.price + (W.mul (seriesPaths h lt)).price * E.price := by
    rw [Paths.mul_price, Matrix.mul_assoc]
    conv_lhs => rhs; rw [series_rec h lt]
    rw [Matrix.mul_add,Matrix.mul_one]
  constructor
  · rw [Paths.mul_price]
    exact (sw.1.right (series_cost h lt)).mono (mul_nonneg hu hn) (le_add_of_nonneg_right he)
  · have a := se.right (series_weight h lt w).flip
    rw [mul_comm v] at a
    have y := (sw.2.mono hu ha).add a (mul_nonneg hu hn) he
    rw [rec', Matrix.transpose_add,Matrix.transpose_mul]
    exact y

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.series_weight
#print axioms XuGap.SignedRows.series_both
