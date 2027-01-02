import SignedRows.OpenMajorant

/-! Domination of each actual open coefficient by its field-independent price, and weighted summation over the full exterior basis. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851 ActualExteriorCoefficientRead851
open scoped ComplexConjugate
variable {S : Type} [LinearOrder S]
local notation "V" => S →₀ ℂ
local notation "Ext" => ExteriorAlgebra ℂ (S →₀ ℂ)
local notation "Q0" => (0 : QuadraticForm ℂ (S →₀ ℂ))
variable [Fintype S]
open ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {ι : Type} {s h : ℝ}

theorem open_le {a : ι → S → ℂ} {p : ι → S → ℝ} (hp : ∀ i j, ‖a i j‖ ≤ p i j)
    (w : List ι) (y : Finset S) :
    ‖actualOutputCoefficient y (openProduct (kernel a) w)‖ ≤ openPrice p w y := by
  induction w generalizing y with
  | nil =>
    have e : (1 : Ext) = actualOutputBasis ∅ := by
      rw [sorted_word, Finset.sort_empty]
      rfl
    rw [openProduct, e, coord_price, openPrice]
    simp only [eq_comm, le_refl]
  | cons i w ih =>
    rw [kernel_add, map_sum, openPrice]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [map_smul, smul_eq_mul, norm_mul]
    apply mul_le_mul (hp i j) _ (norm_nonneg _) ((norm_nonneg _).trans (hp i j))
    refine (create_price j _ _).trans ?_
    exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (ih u) (price_nn _ _ _)

theorem insert_sum {p : Finset S → ℝ} (hp : ∀ u, 0 ≤ p u) (hh : 0 ≤ h) (j : S) :
    (∑ y : Finset S, h^y.card * ∑ u, p u * insertPrice j u y) ≤
      h * ∑ u : Finset S, h^u.card * p u := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  simp_rw [mul_left_comm _ (p u)]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ (p u)]
  exact mul_le_mul_of_nonneg_left (insert_price j u hh) (hp u)

theorem open_total {p : ι → S → ℝ} (hp : ∀ i j, 0 ≤ p i j) (hh : 0 ≤ h)
    (hr : ∀ i, ∑ j, p i j ≤ s) (w : List ι) :
    (∑ y : Finset S, h^y.card * openPrice p w y) ≤ (h*s)^w.length := by
  induction w with
  | nil => simp [openPrice]
  | cons i w ih =>
    rw [List.length_cons, pow_succ']
    simp only [openPrice, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hi := (Finset.sum_nonneg fun j _ => hp i j).trans (hr i)
    calc
      _ ≤ ∑ j, p i j * (h * (h*s)^w.length) := by
        apply Finset.sum_le_sum
        intro j _
        simp_rw [mul_left_comm _ (p i j)]
        simp only [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((insert_sum (openPrice_nn hp w) hh j).trans
          (mul_le_mul_of_nonneg_left ih hh)) (hp i j)
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_comm h s, mul_assoc]
        simpa only [mul_comm h s] using
          mul_le_mul_of_nonneg_right (hr i) (show 0 ≤ h * (h*s)^w.length by positivity)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.open_le
#print axioms XuGap.SignedRows.insert_sum
#print axioms XuGap.SignedRows.open_total
