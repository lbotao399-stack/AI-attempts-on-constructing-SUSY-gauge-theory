import TargetGradedClusters.Modes

/-! Counting by dyadic shells saves one full power in the relative translation sum. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
open Finset
def summand (d : ℕ) (z : Fin d → ℤ) := 1/((radius z:ℝ) + 1)^(d+1)

theorem shell {d : ℕ} (s : Finset (Fin d → ℤ)) (l : ℕ)
    (h : ∀ z ∈ s, 2^l ≤ radius z+1 ∧ radius z+1 < 2^(l+1)) :
    ∑ z ∈ s, summand d z ≤ (4:ℝ)^d * (1/2)^l := by
  have a : s ⊆ box d (2^(l+1)-1) := by
    intro z e
    apply radius_mem_box
    have := (h z e).2
    omega
  have m := (card_le_card a).trans_eq (card_box _ _)
  have u : (s.card : ℝ) ≤ (4*2^l:ℝ)^d := by
    have v : 2*(2^(l+1)-1)+1 ≤ 4*2^l := by
      rw [pow_succ]
      have t : 0 < 2^l := by positivity
      omega
    exact_mod_cast m.trans (Nat.pow_le_pow_left v d)
  calc
    _ ≤ ∑ _z ∈ s, 1/((2:ℝ)^l)^(d+1) := by
      refine sum_le_sum fun z hz => one_div_le_one_div_of_le (by positivity) ?_
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (h z hz).1
    _ ≤ (4*2^l:ℝ)^d * (1/((2:ℝ)^l)^(d+1)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right u (by positivity)
    _ = _ := by
      rw [mul_pow,pow_succ,one_div,div_pow,one_pow]
      field_simp

end
end TargetGradedClusters

#print axioms TargetGradedClusters.summand
#print axioms TargetGradedClusters.shell
