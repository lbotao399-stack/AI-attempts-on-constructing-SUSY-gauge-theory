import XuGap.SourceTop
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Unsaturated directions force a zero coefficient

If the kernel contains an invisible vector, a singular projection
preserves both the action and the source rows. The polynomial change
of variables then forces the entire coefficient to vanish.
-/

noncomputable section
open Matrix Equiv
namespace XuGap

variable {I K P : Type*} [Fintype I] [DecidableEq I]

def eraseDirection (v u : I → ℂ) : CBlock I :=
  1 - vecMulVec v u

theorem eraseDirection_singular {v u : I → ℂ} (hv : v ≠ 0) (hu : u ⬝ᵥ v = 1) :
    (eraseDirection v u).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,hv,?_⟩
  rw [eraseDirection, sub_mulVec, one_mulVec, sub_eq_zero]
  funext i
  change v i = ∑ j, v i * u j * v j
  simp only [mul_assoc, ← Finset.mul_sum]
  change v i = v i * (u ⬝ᵥ v)
  rw [hu, mul_one]

theorem eraseDirection_preserves {B : Matrix K I ℂ} {v : I → ℂ} (hb : B *ᵥ v = 0)
    (u : I → ℂ) : B * eraseDirection v u = B := by
  rw [eraseDirection, Matrix.mul_sub, Matrix.mul_one]
  suffices B * vecMulVec v u = 0 by rw [this, sub_zero]
  ext i j
  simp only [mul_apply, vecMulVec_apply, ← mul_assoc, ← Finset.sum_mul, Matrix.zero_apply]
  change (B *ᵥ v) i * u j = 0
  rw [hb, Pi.zero_apply, zero_mul]

theorem invisible_direction {A : CBlock I} (ha : Aᵀ = -A) {B : Matrix K I ℂ}
    {v : I → ℂ} (hv : v ≠ 0) (hk : A *ᵥ v = 0) (hb : B *ᵥ v = 0) :
    ∃ Y : CBlock I, Y.det = 0 ∧ Yᵀ * A * Y = A ∧ B * Y = B := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let u : I → ℂ := Pi.single i (v i)⁻¹
  have hu : u ⬝ᵥ v = 1 := (single_dotProduct _ _ _).trans (inv_mul_cancel₀ hi)
  have hy := eraseDirection_preserves hk u
  have ht := congrArg Matrix.transpose hy
  rw [transpose_mul, ha, mul_neg, neg_inj] at ht
  exact ⟨eraseDirection v u, eraseDirection_singular hv hu, by rw [ht,hy],
    eraseDirection_preserves hb u⟩

variable [Fintype K] [Fintype P]

omit [DecidableEq I] in
theorem fewer_rows_invisible (A : CBlock I) (B : Matrix K I ℂ)
    (hl : Fintype.card K < Module.finrank ℂ (LinearMap.ker A.mulVecLin)) :
    ∃ v : I → ℂ, v ≠ 0 ∧ A *ᵥ v = 0 ∧ B *ᵥ v = 0 := by
  let T := B.mulVecLin.comp (LinearMap.ker A.mulVecLin).subtype
  have hn : LinearMap.ker T ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_pi]; exact hl)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨v.val, fun h => hne (Subtype.ext h), v.property, hv⟩

theorem sourceTop_unsaturated [DecidableEq K] [DecidableEq P]
    (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (ha : Aᵀ = -A) (B : Matrix K I ℂ)
    (hl : Fintype.card K < Module.finrank ℂ (LinearMap.ker A.mulVecLin)) :
    sourceTop e A B = 0 := by
  obtain ⟨v,hv,hk,hb⟩ := fewer_rows_invisible A B hl
  obtain ⟨Y,hd,he,hy⟩ := invisible_direction ha hv hk hb
  simpa only [hd, he, hy, mul_zero] using sourceTop_change e A Y B

end XuGap

#print axioms XuGap.eraseDirection_singular
#print axioms XuGap.eraseDirection_preserves
#print axioms XuGap.invisible_direction
#print axioms XuGap.fewer_rows_invisible
#print axioms XuGap.sourceTop_unsaturated
