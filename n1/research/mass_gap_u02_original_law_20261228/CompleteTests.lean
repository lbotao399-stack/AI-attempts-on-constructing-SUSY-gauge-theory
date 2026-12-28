import XuGap.RowComplement

/-!
# Completing independent rows to coordinates of determinant nonzero

Right-inverse columns precede the kernel basis. Their ordering is
the same equivalence used to read the source coefficient.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K J : Type*}

def completeTests (e : (K ⊕ J) ≃ I) (X : Matrix I K ℂ) (D : Matrix I J ℂ) : CBlock I :=
  fun i j => Sum.elim (X i) (D i) (e.symm j)

theorem completeTests_left (e : (K ⊕ J) ≃ I) (X : Matrix I K ℂ) (D : Matrix I J ℂ)
    (i : I) (a : K) : completeTests e X D i (e (.inl a)) = X i a := by
  simp [completeTests]

theorem completeTests_right (e : (K ⊕ J) ≃ I) (X : Matrix I K ℂ) (D : Matrix I J ℂ)
    (i : I) (b : J) : completeTests e X D i (e (.inr b)) = D i b := by
  simp [completeTests]

variable [Fintype I] [Fintype K] [Fintype J]

theorem completeTests_fill (e : (K ⊕ J) ≃ I) (X : Matrix I K ℂ) (D : Matrix I J ℂ)
    (w : J → ℂ) : completeTests e X D *ᵥ fillComplement e w = D *ᵥ w := by
  funext i
  rw [mulVec,dotProduct,← e.sum_comp,Fintype.sum_sum_type]
  simp only [fillComplement_left,fillComplement_right,mul_zero,Finset.sum_const_zero,zero_add,
    completeTests_right]
  rfl

variable [DecidableEq I] [DecidableEq K]

omit [Fintype K] in
theorem completeTests_rows (e : (K ⊕ J) ≃ I) {B : Matrix K I ℂ}
    {X : Matrix I K ℂ} (hx : B * X = 1) {D : Matrix I J ℂ} (hd : isKernelBasis B D) :
    B * completeTests e X D = coordinateRows (fun a => e (.inl a)) := by
  ext a i
  obtain ⟨b|b,rfl⟩ := e.surjective i
  · rw [Matrix.mul_apply]
    simp only [completeTests_left]
    change (B * X) a b = _
    simp [hx,coordinateRows,Matrix.one_apply]
  · rw [Matrix.mul_apply]
    simp only [completeTests_right]
    change (B * D) a b = _
    simp [isKernelBasis_zero hd,coordinateRows,Matrix.one_apply]

theorem completeTests_det (e : (K ⊕ J) ≃ I) {B : Matrix K I ℂ}
    {X : Matrix I K ℂ} (hx : B * X = 1) {D : Matrix I J ℂ} (hd : isKernelBasis B D) :
    (completeTests e X D).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hleft : (B * completeTests e X D) *ᵥ v = 0 := by rw [← mulVec_mulVec,he,mulVec_zero]
  rw [completeTests_rows e hx hd,coordinateRows] at hleft
  have hl (a : K) : v (e (.inl a)) = 0 := by
    change ((1 : CBlock I) *ᵥ v) ∘ (fun j => e (.inl j)) = 0 at hleft
    rw [one_mulVec] at hleft
    exact congrFun hleft a
  let w (b : J) := v (e (.inr b))
  have hw : v = fillComplement e w := by
    funext i
    obtain ⟨a|a,rfl⟩ := e.surjective i
    · rw [fillComplement_left,hl]
    rw [fillComplement_right]
  rw [hw,completeTests_fill] at he
  have hw0 := hd.1 (he.trans (mulVec_zero D).symm)
  apply hv
  rw [hw,hw0]
  funext i
  obtain ⟨a|a,rfl⟩ := e.surjective i
  · rw [fillComplement_left,Pi.zero_apply]
  rw [fillComplement_right,Pi.zero_apply,Pi.zero_apply]

end XuGap

#print axioms XuGap.completeTests_left
#print axioms XuGap.completeTests_right
#print axioms XuGap.completeTests_fill
#print axioms XuGap.completeTests_rows
#print axioms XuGap.completeTests_det
