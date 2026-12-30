import SignedRows.RowEnergy

/-! Apply the coefficient estimate to the unmodified recursion in OriginalActualWickOrderedRecords851, including the vacuum and the empty occurrence type. -/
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

theorem vacuum_size : sizeSq (1 : Ext) = 1 := by
  have h : actualOutputBasis (∅ : Finset S) = (1 : Ext) := by
    rw [sorted_word, Finset.sort_empty]
    rfl
  apply Complex.ofReal_injective
  rw [← form_self, ← h, form_basis, if_pos rfl, Complex.ofReal_one]

theorem wick_energy (c : S → S → ℂ) (w : List S) {q : ℝ}
    (h : ∀ i ∈ w, ∑ j, ‖c i j‖^2 ≤ q^2) :
    sizeSq (actualWickState (signedBasis S) (signedContraction S c) w) ≤ (1+q^2)^w.length := by
  induction w with
  | nil => rw [actualWickState, vacuum_size, List.length_nil, pow_zero]
  | cons i w ih =>
    rw [List.length_cons, pow_succ']
    refine (row_bound c i (actualWickState (signedBasis S) (signedContraction S c) w)).trans ?_
    exact mul_le_mul (add_le_add le_rfl (h i (List.mem_cons_self ..)))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) (sizeSq_nn _) (by positivity)

theorem wick_coordinate (c : S → S → ℂ) (w : List S) {q : ℝ}
    (h : ∀ i ∈ w, ∑ j, ‖c i j‖^2 ≤ q^2) (u : Finset S) :
    ‖actualOutputCoefficient u (actualWickState (signedBasis S) (signedContraction S c) w)‖ ≤
      (Real.sqrt (1+q^2))^w.length := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity)]
  refine le_trans ?_ (wick_energy c w h)
  exact Finset.single_le_sum (f := fun u =>
    ‖actualOutputCoefficient u (actualWickState (signedBasis S) (signedContraction S c) w)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ u)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.vacuum_size
#print axioms XuGap.SignedRows.wick_energy
#print axioms XuGap.SignedRows.wick_coordinate
