import XuGap.OverlapOrthogonality

/-!
# A pencil for the full centered source

The auxiliary and physical coordinates are independent integration
variables. Both receive the same source. A paired change therefore
hits all four blocks. Injectivity reduces to a single equation on
the physical space without a Schur inverse.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {I : Type*} [Fintype I] [DecidableEq I]

def pairPencil (C D Z : CBlock I) : CBlock (I ⊕ I) :=
  fromBlocks (C * D + C * Z) (C * Z) (C * Z) (-C + C * Z)

def pairInjective (D Z : CBlock I) : Prop :=
  ∀ x : I → ℂ, D *ᵥ x + Z *ᵥ ((1-D) *ᵥ x) = 0 → x = 0

theorem pairInjective_left (Z : CBlock I) : pairInjective 1 Z := by
  intro x
  simp

theorem pairInjective_right (D : CBlock I) : pairInjective D 1 := by
  intro x
  simp only [one_mulVec,sub_mulVec,add_sub_cancel,imp_self]

omit [DecidableEq I] in
theorem pairPencil_blocks (C D Z : CBlock I) (w : I ⊕ I → ℂ) :
    let x := w ∘ Sum.inl
    let y := w ∘ Sum.inr
    pairPencil C D Z *ᵥ w =
      Sum.elim (C *ᵥ (D *ᵥ x + Z *ᵥ (x+y))) (C *ᵥ (-y + Z *ᵥ (x+y))) := by
  dsimp only
  rw [pairPencil,fromBlocks_mulVec]
  simp only [add_mulVec,neg_mulVec,Matrix.mulVec_add,Matrix.mulVec_neg,
    mulVec_mulVec,add_assoc,add_left_comm,add_comm]

theorem pairPencil_det_ne {C D Z : CBlock I} (hc : Cᵀ * C = 1)
    (h : pairInjective D Z) : (pairPencil C D Z).det ≠ 0 := by
  intro he
  obtain ⟨w,hw,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let x := w ∘ Sum.inl
  let y := w ∘ Sum.inr
  rw [pairPencil_blocks] at hz
  have cancel (v : I → ℂ) (hv : C *ᵥ v = 0) : v = 0 := by
    have ht := congrArg (fun y => Cᵀ *ᵥ y) hv
    dsimp only at ht
    rwa [mulVec_mulVec,hc,one_mulVec,mulVec_zero] at ht
  have hx : D *ᵥ x + Z *ᵥ (x+y) = 0 :=
    cancel _ (funext fun i => congrFun hz (.inl i))
  have hy : -y + Z *ᵥ (x+y) = 0 :=
    cancel _ (funext fun i => congrFun hz (.inr i))
  have hxy : Z *ᵥ (x+y) = y := by rw [neg_add_eq_zero] at hy; exact hy.symm
  rw [hxy] at hx
  have hu : y = -(D *ᵥ x) := eq_neg_of_add_eq_zero_right hx
  have hx0 : x = 0 := by
    apply h x
    rw [sub_mulVec,one_mulVec,sub_eq_add_neg,← hu,hxy,hx]
  have hy0 : y = 0 := by rw [hu,hx0,mulVec_zero,neg_zero]
  apply hw
  funext i
  cases i with
  | inl a => exact congrFun hx0 a
  | inr b => exact congrFun hy0 b

omit [DecidableEq I] in
theorem pairPencil_zero (C D : CBlock I) :
    pairPencil C D 0 = jointForm (C * D) (-C) := by
  simp only [pairPencil,jointForm,mul_zero,add_zero]

omit [DecidableEq I] in
theorem pairPencil_skew {C D Z : CBlock I}
    (hc : Cᵀ = -C) (hd : (C*D)ᵀ = -(C*D)) (hz : (C*Z)ᵀ = -(C*Z)) :
    (pairPencil C D Z)ᵀ = -pairPencil C D Z := by
  simp only [pairPencil,fromBlocks_transpose,transpose_add,transpose_neg,hc,hd,hz,
    ← neg_add,fromBlocks_neg]

end XuGap

#print axioms XuGap.pairInjective_left
#print axioms XuGap.pairInjective_right
#print axioms XuGap.pairPencil_blocks
#print axioms XuGap.pairPencil_det_ne
#print axioms XuGap.pairPencil_zero
#print axioms XuGap.pairPencil_skew
