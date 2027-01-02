import TargetThinAnnihilator.Blocks

/-! Pair expansion before taking absolute values. Append each ordered pair on the right of the list of insertions. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable (f : Grass n →ₗ[ℂ] ℂ)
def layer (M : Matrix n n ℂ) (P : List n) (k : ℕ) : ℂ :=
  f (word P * form M ^ k)

theorem layer_zero (M : Matrix n n ℂ) (P : List n) :
    layer f M P 0 = f (word P) := by simp [layer]

theorem two_more (P : List n) (i j : n) :
    word (P ++ [i,j]) = word P * gen i * gen j := by
  rw [word_append, mul_assoc]
  simp [word]

theorem layer_succ (M : Matrix n n ℂ) (P : List n) (k : ℕ) :
    layer f M P (k+1) =
    ∑ i, ∑ j, (M i j / 2) * layer f M (P ++ [i,j]) k := by
  unfold layer
  rw [pow_succ', ← mul_assoc]
  simp only [form, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    map_sum, map_smul, smul_eq_mul, Finset.mul_sum, two_more, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem layer_kill (M : Matrix n n ℂ) (P : List n) (k : ℕ) {i j : n}
    (h : i ∈ P ∨ j ∈ P ∨ j = i) :
    layer f M (P ++ [i,j]) k = 0 := by
  have hkill : word (P ++ [i,j]) = 0 := by
    rw [two_more]
    rcases h with hi | hj | rfl
    · rw [word_kill hi, zero_mul]
    · rw [mul_assoc, gen_swap, mul_neg, ← mul_assoc, word_kill hj, zero_mul, neg_zero]
    · rw [mul_assoc, gen_sq, mul_zero]
  simp [layer, hkill]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.layer
#print axioms TargetThinAnnihilator.layer_zero
#print axioms TargetThinAnnihilator.two_more
#print axioms TargetThinAnnihilator.layer_succ
#print axioms TargetThinAnnihilator.layer_kill
