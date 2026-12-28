import XuGap.OrderedVariation
import XuGap.SkewSaturation

/-!
# A source equation at any ordered position with no contact

A nonzero term would make the form restricted to the remaining
coordinates regular. The vector of the equation belongs to its radical.
-/

noncomputable section
open Matrix
namespace XuGap

variable {N k : ℕ} {I : Type*} [Fintype I]

theorem shear_self_zero (A : CBlock I) (ha : Aᵀ = -A) (v : I → ℂ) :
    (v ᵥ* A) ⬝ᵥ v = 0 := by
  have he := dotProduct_mulVec v A v
  rw [shear_skew A ha v,dotProduct_neg,dotProduct_comm] at he
  exact (mul_eq_zero.mp ((two_mul _).trans (neg_eq_iff_add_eq_zero.mp he))).resolve_left
    (by norm_num : (2 : ℂ) ≠ 0)

theorem regular_equation_zero (A : CBlock I) (ha : Aᵀ = -A)
    (B : Matrix (Fin k) I ℂ) (j : Fin k) (v : I → ℂ)
    (hj : B j = v ᵥ* A) (hb : B *ᵥ v = 0) (hr : regularOnRows A B) : v = 0 := by
  apply hr v hb
  intro w hw
  have hi : B j ⬝ᵥ w = 0 := congrFun hw j
  rw [shear_skew A ha,dotProduct_neg,dotProduct_comm,← hj,hi,neg_zero]

variable [DecidableEq I]

theorem inSlot_equation_zero (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I) (ha : Aᵀ = -A)
    (B : Matrix (Fin k) I ℂ) (j : Fin k) (v : I → ℂ)
    (h : ∀ i, i ≠ j → B i ⬝ᵥ v = 0) : inSlot o hn A B j (v ᵥ* A) = 0 := by
  let R := B.updateRow j (v ᵥ* A)
  have hb : R *ᵥ v = 0 := by
    funext i
    change R i ⬝ᵥ v = 0
    by_cases e : i = j
    · rw [e,show R j = _ from updateRow_self]
      exact shear_self_zero A ha v
    rw [show R i = _ from updateRow_ne e]
    exact h i e
  by_contra he
  have hr := ((slotWord_nonzero_iff o hn A ha R).mp he).2.2
  have hz := regular_equation_zero A ha R j v updateRow_self hb hr
  rw [hz,zero_vecMul,map_zero] at he
  exact he rfl

theorem inSlot_eigen (o : I ≃ Fin N) (hn : 0 < N) (A : CBlock I)
    (B : Matrix (Fin k) I ℂ) (j : Fin k) (z : ℂ) :
    inSlot o hn A B j (z • B j) = z * slotWord o A B := by
  rw [map_smul,inSlot_original,smul_eq_mul]

end XuGap

#print axioms XuGap.shear_self_zero
#print axioms XuGap.regular_equation_zero
#print axioms XuGap.inSlot_equation_zero
#print axioms XuGap.inSlot_eigen
