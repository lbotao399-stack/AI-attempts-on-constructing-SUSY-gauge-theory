import XuGap.SourceTop

/-!
# Linearity in each insertion

The integrand is a polynomial without any denominator depending on
the matrix. Multilinearity holds even at a degenerate background.
-/

noncomputable section
open Matrix
namespace XuGap

variable {I K P : Type*} [Fintype K] [DecidableEq K]

theorem linearWord_update (B : Matrix K I ℂ) (k : K) (v : I → ℂ) (g : K → I) :
    linearWord (B.updateRow k v) g = v (g k) * ∏ i ∈ Finset.univ.erase k, B i (g i) := by
  rw [linearWord, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), updateRow_self]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [updateRow_ne (Finset.ne_of_mem_erase hi)]

variable [Fintype I] [DecidableEq I] [Fintype P]

theorem sourceTop_add_row (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (B : Matrix K I ℂ)
    (k : K) (v w : I → ℂ) :
    sourceTop e A (B.updateRow k (v + w)) =
      sourceTop e A (B.updateRow k v) + sourceTop e A (B.updateRow k w) := by
  simp only [sourceTop, berezinTop, sourceWord, linearWord_update, Pi.add_apply,
    add_mul, mul_add, Finset.sum_add_distrib, add_div]

theorem sourceTop_smul_row (e : (K ⊕ Paired P) ≃ I) (A : CBlock I) (B : Matrix K I ℂ)
    (k : K) (c : ℂ) (v : I → ℂ) :
    sourceTop e A (B.updateRow k (c • v)) = c * sourceTop e A (B.updateRow k v) := by
  rw [sourceTop, sourceTop, ← mul_div_assoc]
  congr 1
  rw [berezinTop, berezinTop, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [sourceWord, linearWord_update, Pi.smul_apply, smul_eq_mul]
  ring

theorem sourceTop_zero_row (e : (K ⊕ Paired P) ≃ I) (A : CBlock I)
    (B : Matrix K I ℂ) {k : K} (h : B k = 0) : sourceTop e A B = 0 := by
  simpa only [zero_smul, ← h, updateRow_eq_self, zero_mul] using
    sourceTop_smul_row e A B k 0 (B k)

end XuGap

#print axioms XuGap.linearWord_update
#print axioms XuGap.sourceTop_add_row
#print axioms XuGap.sourceTop_smul_row
#print axioms XuGap.sourceTop_zero_row
