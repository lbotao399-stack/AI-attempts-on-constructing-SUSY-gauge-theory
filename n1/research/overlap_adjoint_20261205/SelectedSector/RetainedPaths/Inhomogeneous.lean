import SignedRows.UniformOutput

/-! Separate budgets at distinct occurrences. No common maximum is taken before the product, so a specified long sender pays only its own activity. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851 ActualExteriorCoefficientRead851
open ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {S Y Ω : Type} [LinearOrder S] [Fintype S] [LinearOrder Y] [Fintype Y]

theorem coordinate (c : S → S → ℂ) (q : S → ℝ)
    (hc : ∀ i, ∑ j, ‖c i j‖^2 ≤ (q i)^2) (w : List S) (u : Finset S) :
    ‖actualOutputCoefficient u (actualWickState (signedBasis S) (signedContraction S c) w)‖ ≤
      (w.map fun i => Real.sqrt (1+(q i)^2)).prod := by
  have pos (v : List S) : 0 ≤ (v.map fun i => Real.sqrt (1+(q i)^2)).prod := by
    induction v with
    | nil => simp
    | cons i w ih => rw [List.map_cons,List.prod_cons]; positivity
  apply le_of_sq_le_sq _ (pos w)
  refine le_trans (Finset.single_le_sum (f := fun u =>
    ‖actualOutputCoefficient u (actualWickState (signedBasis S) (signedContraction S c) w)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ u)) ?_
  change sizeSq _ ≤ _
  induction w with
  | nil => simp [actualWickState,vacuum_size]
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons,mul_pow,Real.sq_sqrt (by positivity)]
    refine (row_bound c i (actualWickState (signedBasis S) (signedContraction S c) w)).trans ?_
    exact mul_le_mul (add_le_add le_rfl (hc i)) ih (sizeSq_nn _) (by positivity)

omit [LinearOrder S] [Fintype S] in
theorem open_product {p : S → Y → ℝ} (hp : ∀ i j, 0 ≤ p i j) {h : ℝ} (hh : 0 ≤ h)
    {s : S → ℝ} (hr : ∀ i, ∑ j, p i j ≤ s i) (w : List S) :
    (∑ y : Finset Y, h^y.card * openPrice p w y) ≤ (w.map fun i => h*s i).prod := by
  have sp (i : S) := (Finset.sum_nonneg fun j _ => hp i j).trans (hr i)
  have pos (v : List S) : 0 ≤ (v.map fun i => h*s i).prod := by
    induction v with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons,List.prod_cons]
      exact mul_nonneg (mul_nonneg hh (sp i)) ih
  induction w with
  | nil => simp [openPrice]
  | cons i w ih =>
    rw [List.map_cons,List.prod_cons]
    simp only [openPrice, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ j, p i j * (h * (w.map fun i => h*s i).prod) := by
        apply Finset.sum_le_sum
        intro j _
        simp_rw [mul_left_comm _ (p i j)]
        simp only [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((insert_sum (openPrice_nn hp w) hh j).trans
          (mul_le_mul_of_nonneg_left ih hh)) (hp i j)
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_comm h (s i), mul_assoc]
        exact mul_le_mul_of_nonneg_right (hr i) (mul_nonneg hh (pos w))

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.coordinate
#print axioms XuGap.RetainedPaths.open_product
