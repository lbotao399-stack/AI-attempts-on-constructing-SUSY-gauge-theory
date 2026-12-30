import SignedRows.LongPrice
import GroupedPaths.RowCosts

/-! Sum the retained long occurrences over every possible outgoing target or contraction partner. The partner multiplicity is the literal fine-slot multiplicity. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {Ω I J : Type} [Fintype J] {α b : ℝ} (A : Paths Ω α I J) (i : I)
    (ha : 0 ≤ α) (χ : ℝ) (k : ℕ)

def longRow (u : Σ j, ↥(longClass (A.get i j) k)) :=
  longPrice (A.get i u.1) χ u.2.val

include ha in
theorem long_row (h : A.cap b) :
    Summable (longRow A i χ k) ∧
    (∑' u, longRow A i χ k u) ≤ Real.exp (2*χ-(k:ℝ)/2)*b := by
  have hj (j : J) := long_total (A.get i j) ha χ k
  have s : Summable (longRow A i χ k) := by
    apply (summable_sigma_of_nonneg (f := longRow A i χ k) (fun u =>
      longPrice_nn (A := A.get i u.1) χ u.2.val)).mpr
    exact ⟨fun j => (hj j).1,(hasSum_fintype _).summable⟩
  refine ⟨s,?_⟩
  rw [s.tsum_sigma,tsum_fintype]
  unfold longRow
  refine (Finset.sum_le_sum (fun j _ => (long_total (A.get i j) ha χ k).2)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h i) (Real.exp_pos _).le

include ha in
theorem long_row_cut {L : ℝ} (h : A.cap (b*L)) (hb : 0 ≤ b)
    (cut : L*Real.exp (-(k:ℝ)/2) ≤ 1) :
    (∑' u, longRow A i χ k u) ≤ Real.exp (2*χ)*b := by
  refine (long_row A i ha χ k h).2.trans ?_
  rw [sub_eq_add_neg, ← neg_div,Real.exp_add,
    show Real.exp (2*χ)*Real.exp (-(k:ℝ)/2)*(b*L) =
      (Real.exp (2*χ)*b)*(L*Real.exp (-(k:ℝ)/2)) by ring]
  exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le hb) cut

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.longRow
#print axioms XuGap.SignedRows.long_row
#print axioms XuGap.SignedRows.long_row_cut
