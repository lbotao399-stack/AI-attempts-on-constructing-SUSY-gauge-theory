import XuGap.AdjointColor
import Mathlib.Data.Matrix.Kronecker

/-!
# A sparse covariant shift with matrix valued link blocks

Rows use the fibre at the forward neighbour. Composition keeps the
matrix factors in path order. The norm estimate on diagonal blocks
uses counting measure, so no power of the number of sites appears.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm Kronecker
namespace XuGap

variable {S C : Type*} [DecidableEq S] [DecidableEq C]

def edgeMatrix (p : S → S) (A : S → Matrix C C ℂ) : Matrix (S × C) (S × C) ℂ :=
  of fun a b => if p a.1 = b.1 then A a.1 a.2 b.2 else 0

theorem edgeMatrix_id : edgeMatrix (id : S → S) (fun _ => (1 : Matrix C C ℂ)) = 1 := by
  ext ⟨x,i⟩ ⟨y,j⟩
  by_cases h : x = y
  · subst y
    simp [edgeMatrix, Matrix.one_apply]
  · simp [edgeMatrix, Matrix.one_apply, h]

omit [DecidableEq C] in
theorem edgeMatrix_sub (p : S → S) (A B : S → Matrix C C ℂ) :
    edgeMatrix p A - edgeMatrix p B = edgeMatrix p (fun x => A x - B x) := by
  ext a b
  by_cases h : p a.1 = b.1 <;> simp [edgeMatrix, h]

omit [DecidableEq C] in
theorem edgeMatrix_star (p q : S → S) (h : ∀ x y, p x = y ↔ q y = x)
    (A : S → Matrix C C ℂ) :
    star (edgeMatrix p A) = edgeMatrix q (fun x => star (A (q x))) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  change star (if p y = x then A y j i else 0) =
    if q x = y then star (A (q x) j i) else 0
  by_cases he : q x = y
  · simp [he, (h y x).mpr he]
  · simp [he, mt (h y x).mp he]

omit [DecidableEq C] in
theorem edgeMatrix_continuous {X : Type*} [TopologicalSpace X] (p : S → S)
    {A : X → S → Matrix C C ℂ} (h : ∀ y i j, Continuous (fun x => A x y i j)) :
    Continuous (fun x => edgeMatrix p (A x)) := by
  apply continuous_matrix
  intro a b
  by_cases he : p a.1 = b.1
  · simpa only [edgeMatrix, of_apply, if_pos he] using h a.1 a.2 b.2
  · simp only [edgeMatrix, of_apply, if_neg he]
    exact continuous_const

variable [Fintype S] [Fintype C]

omit [DecidableEq C] in
theorem edgeMatrix_mulVec (p : S → S) (A : S → Matrix C C ℂ)
    (v : S × C → ℂ) (x : S) (i : C) :
    (edgeMatrix p A *ᵥ v) (x,i) = (A x *ᵥ fun j => v (p x,j)) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, edgeMatrix, ite_mul]

theorem edgeMatrix_mul (p q : S → S) (A B : S → Matrix C C ℂ) :
    edgeMatrix p A * edgeMatrix q B = edgeMatrix (q ∘ p) (fun x => A x * B (p x)) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  funext ⟨x,j⟩
  simp only [edgeMatrix_mulVec, Function.comp_apply, mulVec_mulVec]

theorem edgeMatrix_unitary (p : Equiv.Perm S) (A : S → Matrix C C ℂ)
    (ha : ∀ x, A x ∈ unitary _) : edgeMatrix p A ∈ unitary _ := by
  have h : ∀ x y, p x = y ↔ p.symm y = x := fun x y => p.apply_eq_iff_eq_symm_apply.trans eq_comm
  rw [unitary.mem_iff, edgeMatrix_star _ _ h, edgeMatrix_mul, edgeMatrix_mul]
  simp only [Equiv.self_comp_symm, Equiv.symm_comp_self, Equiv.symm_apply_apply,
    unitary.star_mul_self_of_mem (ha _), unitary.mul_star_self_of_mem (ha _),
    edgeMatrix_id, and_self]

theorem matrixHilbertSquare (A : Matrix C C ℂ) {r : ℝ} (h : ‖A‖ ≤ r) (x : C → ℂ) :
    (∑ j, ‖(A *ᵥ x) j‖ ^ 2) ≤ r ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  let v : EuclideanSpace ℂ C := (EuclideanSpace.equiv C ℂ).symm x
  have hv := (A.l2_opNorm_mulVec v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
  have hv' := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hv'
  exact hv'

theorem edgeMatrix_diag_bound (A : S → Matrix C C ℂ) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ x, ‖A x‖ ≤ r) : ‖edgeMatrix id A‖ ≤ r := by
  apply matrixHilbertBound _ hr
  intro v
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  simp only [edgeMatrix_mulVec, id_eq]
  exact matrixHilbertSquare (A x) (ha x) _

theorem edgeMatrix_diag_sub_one (A : S → Matrix C C ℂ) {r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ x, ‖A x - 1‖ ≤ r) : ‖edgeMatrix id A - 1‖ ≤ r := by
  rw [← edgeMatrix_id (S := S) (C := C), edgeMatrix_sub]
  exact edgeMatrix_diag_bound _ hr ha

omit [Fintype S] [Fintype C] [DecidableEq C] in
theorem identity_kronecker_edge (B : Matrix C C ℂ) :
    (1 : Matrix S S ℂ) ⊗ₖ B = edgeMatrix id (fun _ => B) := by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp [Matrix.kronecker_apply, edgeMatrix, Matrix.one_apply, ite_mul]

theorem identity_kronecker_bound (B : Matrix C C ℂ) :
    ‖(1 : Matrix S S ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
  rw [identity_kronecker_edge]
  exact edgeMatrix_diag_bound _ (norm_nonneg B) (fun _ => le_rfl)

end XuGap

#print axioms XuGap.edgeMatrix_id
#print axioms XuGap.edgeMatrix_sub
#print axioms XuGap.edgeMatrix_star
#print axioms XuGap.edgeMatrix_continuous
#print axioms XuGap.edgeMatrix_mulVec
#print axioms XuGap.edgeMatrix_mul
#print axioms XuGap.edgeMatrix_unitary
#print axioms XuGap.matrixHilbertSquare
#print axioms XuGap.edgeMatrix_diag_bound
#print axioms XuGap.edgeMatrix_diag_sub_one
#print axioms XuGap.identity_kronecker_edge
#print axioms XuGap.identity_kronecker_bound
