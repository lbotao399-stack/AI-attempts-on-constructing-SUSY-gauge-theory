import SignedRows.SeriesRows

/-! Record both bounds at a defect cap of one half. The fine length gain is retained in the square sums. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {α q d : ℝ}
  {l : I → ℝ} {r : J → ℝ} {E : Paths Ω α J J}
  (h : weighted E.price r r q) (lt : q < 1)

variable {W : Paths Ω α I J} {R : ℝ}

omit [DecidableEq J] in
theorem weighted.mono {Z : Matrix I J ℝ} (u : weighted Z l r d) (hd : d ≤ R) :
    weighted Z l r R :=
  ⟨u.nn,u.pos.trans hd,u.lhs,u.rhs,
    fun i => (u.row i).trans (mul_le_mul_of_nonneg_right hd (u.lhs i).le),
    fun j => (u.col j).trans (mul_le_mul_of_nonneg_right hd (u.rhs j).le)⟩

theorem series_cap (hq : q ≤ 1/2) (hd : 1 ≤ d) (w : weighted W.price l r d)
    (sw : relativeBoth W.price l r (d/R^2)) (se : relativeRows E.price.transpose r (d/R^2)) :
    weighted (W.mul (seriesPaths h lt)).price l r (2*d) ∧
    relativeBoth (W.mul (seriesPaths h lt)).price l r (4*d^2/R^2) := by
  have p : 0 ≤ (1-q)⁻¹ := (series_cost h lt).pos
  have b : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr lt)]
    linarith
  have d0 := w.pos
  have c := div_nonneg d0 (sq_nonneg R)
  have t : d*(1-q)⁻¹ ≤ 2*d := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right b d0
  refine ⟨(series_weight h lt w).mono t,(series_both h lt w sw se c c).mono
    (add_nonneg (mul_nonneg c p) (mul_nonneg (mul_nonneg d0 p) c)) ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left b c) (mul_le_mul_of_nonneg_right t c)).trans ?_
  rw [div_mul_eq_mul_div,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg R)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.weighted.mono
#print axioms XuGap.SignedRows.series_cap
