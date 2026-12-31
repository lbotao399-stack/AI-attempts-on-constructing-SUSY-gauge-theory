import FreePermutationGramLite
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact finite-column removal of an open particle mode.
The native determinant Laplace expansion supplies the CAR sign
(-1)^row, and the unsigned counterpart is the actual permanent.
No statistical factor is hidden: the open amplitudes use both
unnormalized permutation sums on literal particle coordinates. -/
noncomputable section
namespace FreeModeLaplaceLite
open scoped BigOperators ComplexConjugate
open Matrix Equiv MeasureTheory FreePermutationGramLite

theorem permanent_column_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    A.permanent = ∑ i : Fin (n+1),
      A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, Matrix.submatrix]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.swap_self, id,
      Equiv.Perm.decomposeFin_symm_apply_succ, Fin.succAbove_zero, Equiv.coe_refl, of_apply]
  · rw [← Matrix.permanent_permute_cols (Fin.cycleRange i), Matrix.permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Fin.succAbove_cycleRange,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Matrix.submatrix, id]

def openMatrix {n : ℕ} (odd : Bool) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ π : Equiv.Perm (Fin n), permWeight odd π * ∏ i : Fin n, A i (π i)

theorem openMatrix_as_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    openMatrix true A = A.det := by
  rw [Matrix.det_apply]
  unfold openMatrix
  apply Fintype.sum_equiv (show Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) from
    ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩)
  intro π
  have e : (∏ i : Fin n, A i (π i)) = ∏ j : Fin n, A (π⁻¹ j) j := by
    exact Fintype.prod_equiv π _ _ (fun i => by simp)
  rw [e]
  simp [permWeight, Equiv.Perm.sign_inv, Units.smul_def, Int.cast_smul_eq_zsmul]

theorem openMatrix_as_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    openMatrix false A = A.permanent := by
  unfold openMatrix Matrix.permanent
  apply Fintype.sum_equiv (show Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) from
    ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩)
  intro π
  simp only [permWeight, if_false, one_mul]
  exact Fintype.prod_equiv π _ _ (fun i => by simp)

theorem openMatrix_column_zero {n : ℕ} (odd : Bool)
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    openMatrix odd A = ∑ i : Fin (n+1),
      (if odd then (-1 : ℂ)^i.val else 1) * A i 0 *
        openMatrix odd (A.submatrix i.succAbove Fin.succ) := by
  cases odd
  · simpa only [openMatrix_as_perm, if_false, one_mul] using permanent_column_zero A
  · simpa only [openMatrix_as_det, if_true] using Matrix.det_succ_column_zero A

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
def attachedColumn {n : ℕ} (a : Fin (n+1) → X → ℂ)
    (B : Matrix (Fin (n+1)) (Fin n) ℂ) (q : X) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j => Fin.cases (a i q) (B i) j

/-- Single exact weighted contraction on one selected mode. After
integrating the first coordinate, the remaining amplitude is the
sum over possible removed field letters with the original prefix
sign. The heat factor can be placed in a i itself, and the leftover
heat in B; no additional particle count multiplier appears. -/
theorem integrated_column_removal {n : ℕ} (odd : Bool)
    (a : Fin (n+1) → X → ℂ) (u : X → ℂ)
    (B : Matrix (Fin (n+1)) (Fin n) ℂ)
    (h : ∀ i, Integrable (fun q => conj (u q) * a i q) μ) :
    (∫ q, conj (u q) * openMatrix odd (attachedColumn a B q) ∂μ) =
      ∑ i : Fin (n+1),
        (if odd then (-1 : ℂ)^i.val else 1) *
          (∫ q, conj (u q) * a i q ∂μ) *
          openMatrix odd (B.submatrix i.succAbove id) := by
  have e (q : X) :
      conj (u q) * openMatrix odd (attachedColumn a B q) =
        ∑ i : Fin (n+1), (if odd then (-1 : ℂ)^i.val else 1) *
          (conj (u q) * a i q) * openMatrix odd (B.submatrix i.succAbove id) := by
    rw [openMatrix_column_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have b : (attachedColumn a B q).submatrix i.succAbove Fin.succ =
        B.submatrix i.succAbove id := rfl
    rw [b]
    simp [attachedColumn]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => ((h i).const_mul _).mul_const _)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const, integral_const_mul]

#print axioms FreeModeLaplaceLite.permanent_column_zero
#print axioms FreeModeLaplaceLite.openMatrix_column_zero
#print axioms FreeModeLaplaceLite.integrated_column_removal
end FreeModeLaplaceLite
