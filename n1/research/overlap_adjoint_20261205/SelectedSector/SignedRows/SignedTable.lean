import SignedRows.OpenSquare
import GroupedPaths.WordMatrices

/-! Restriction of physical open and pair rows to an injective ordered word. The external weight is applied exactly once at every surviving target. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualWickLetterWeight851 ActualWickTablePolynomial851
variable {K Y : Type} [Fintype K] [Fintype Y] [LinearOrder Y]
  {n : ℕ} {h s b : ℝ} (op : Matrix K Y ℂ) (pr : Matrix K K ℂ) (key : Fin n ↪ K)

theorem sub_row (i : Fin n) :
    ∑ j, ‖pr (key i) (key j)‖^2 ≤ ∑ j, ‖pr (key i) j‖^2 := by
  let r := fun j => ‖pr (key i) j‖^2
  change ∑ j, r (key j) ≤ ∑ j, r j
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [Fintype K] in
theorem table_weight (hh : 0 < h) (y : Finset Y) :
    h^y.card * ‖wordUnscaled op pr key y‖ = h^n * ‖wordRead op pr key h y‖ := by
  have e := actualTableLetterWeight (fun _ => (Finset.univ : Finset Y).toList)
    (fun i y => op (key i) y) (fun i j => pr (key i) (key j)) (List.finRange n) y
    (h : ℂ) (Complex.ofReal_ne_zero.mpr hh.ne')
  simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh,
    List.length_finRange, wordRead, wordUnscaled] using congrArg norm e.symm

theorem signed_read (hh : 0 < h) (o : ∀ i, ∑ y, ‖op i y‖ ≤ s)
    (p : ∀ i, ∑ j, ‖pr i j‖^2 ≤ b^2) :
    (∑ y, ‖wordRead op pr key h y‖) ≤ (Real.sqrt ((1+b^2)*(1+(h*s)^2))/h)^n := by
  rw [div_pow, le_div_iff₀ (pow_pos hh _), mul_comm, Finset.mul_sum]
  simp_rw [← table_weight op pr key hh]
  have d := square_read (a := fun i y => op (key i) y) (fun _ _ => le_rfl)
    hh.le (fun i => o (key i)) (fun i j => pr (key i) (key j))
    (fun i => (sub_row pr key i).trans (p (key i))) (List.finRange n) (by simp)
  simpa only [List.length_finRange, wordUnscaled] using d

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.sub_row
#print axioms XuGap.SignedRows.table_weight
#print axioms XuGap.SignedRows.signed_read
