import XuGap.SourceOrder
import XuGap.PfaffianSquare

/-!
# Saturation by coordinates on the kernel

If restriction to a chosen ordered coordinate set is bijective
on the kernel, the complementary skew form is nonsingular. This
tests a source without diagonalizing or dividing by the full matrix.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K J P : Type*} [Fintype I]

def readsKernel (A : CBlock I) (s : K → I) : Prop :=
  (∀ v : I → ℂ, A *ᵥ v = 0 → (∀ k, v (s k) = 0) → v = 0) ∧
  (∀ w : K → ℂ, ∃ v : I → ℂ, A *ᵥ v = 0 ∧ ∀ k, v (s k) = w k)

def fillComplement (e : (K ⊕ J) ≃ I) (w : J → ℂ) (i : I) : ℂ :=
  Sum.elim (fun _ => 0) w (e.symm i)

omit [Fintype I] in
theorem fillComplement_left (e : (K ⊕ J) ≃ I) (w : J → ℂ) (k : K) :
    fillComplement e w (e (Sum.inl k)) = 0 := by
  rw [fillComplement, e.symm_apply_apply]
  rfl

omit [Fintype I] in
theorem fillComplement_right (e : (K ⊕ J) ≃ I) (w : J → ℂ) (j : J) :
    fillComplement e w (e (Sum.inr j)) = w j := by
  rw [fillComplement, e.symm_apply_apply]
  rfl

variable [Fintype K] [Fintype J]

theorem fillComplement_mul (e : (K ⊕ J) ≃ I) (A : CBlock I) (w : J → ℂ) (j : J) :
    (A *ᵥ fillComplement e w) (e (Sum.inr j)) =
      (A.submatrix (fun l => e (Sum.inr l)) (fun l => e (Sum.inr l)) *ᵥ w) j := by
  rw [mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
  simp only [fillComplement_left, fillComplement_right, mul_zero, Finset.sum_const_zero, zero_add]
  rfl

theorem skew_kernel_left (A : CBlock I) (ha : Aᵀ = -A) {v : I → ℂ} (hv : A *ᵥ v = 0) :
    v ᵥ* A = 0 := by
  rw [← mulVec_transpose, ha, neg_mulVec, hv, neg_zero]

theorem complement_det [DecidableEq K] [DecidableEq J] (e : (K ⊕ J) ≃ I)
    (A : CBlock I) (ha : Aᵀ = -A) (hs : readsKernel A (fun k => e (Sum.inl k))) :
    (A.submatrix (fun l => e (Sum.inr l)) (fun l => e (Sum.inr l))).det ≠ 0 := by
  intro hd
  obtain ⟨w, hw, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let u := fillComplement e w
  have hr (j : J) : (A *ᵥ u) (e (Sum.inr j)) = 0 :=
    (fillComplement_mul e A w j).trans (congrFun hz j)
  have hl (k : K) : (A *ᵥ u) (e (Sum.inl k)) = 0 := by
    obtain ⟨v,hv,he⟩ := hs.2 (Pi.single k 1)
    have h : v ⬝ᵥ A *ᵥ u = 0 := by
      rw [dotProduct_mulVec, skew_kernel_left A ha hv, zero_dotProduct]
    rw [dotProduct, ← e.sum_comp, Fintype.sum_sum_type] at h
    simp only [he, hr, mul_zero, Finset.sum_const_zero, add_zero] at h
    change Pi.single k (1 : ℂ) ⬝ᵥ (fun i => (A *ᵥ u) (e (Sum.inl i))) = 0 at h
    rw [single_dotProduct, one_mul] at h
    exact h
  have hu : A *ᵥ u = 0 := by
    funext i
    obtain ⟨k|j,rfl⟩ := e.surjective i
    · exact hl k
    · exact hr j
  have he := hs.1 u hu (fillComplement_left e w)
  apply hw
  funext j
  exact (fillComplement_right e w j).symm.trans (congrFun he (e (Sum.inr j)))

theorem minor_saturates [Fintype P] [DecidableEq K] [DecidableEq P] [DecidableEq I]
    (e a : (K ⊕ Paired P) ≃ I) (A : CBlock I) (ha : Aᵀ = -A)
    (hs : readsKernel A (fun k => a (Sum.inl k))) :
    sourceTop e A (selectedRows a) ≠ 0 := by
  have hr : (remainingBlock a A)ᵀ = -remainingBlock a A := by
    rw [remainingBlock, transpose_submatrix, ha]
    rfl
  have hp := (orderedPf_ne_zero _ hr).mpr (complement_det a A ha hs)
  rw [sourceTop_minor]
  apply mul_ne_zero _ hp
  intro he
  have hh := permutationWeight_square (e.symm.trans a)
  rw [he, zero_mul] at hh
  exact zero_ne_one hh

end XuGap

#print axioms XuGap.fillComplement_left
#print axioms XuGap.fillComplement_right
#print axioms XuGap.fillComplement_mul
#print axioms XuGap.skew_kernel_left
#print axioms XuGap.complement_det
#print axioms XuGap.minor_saturates
