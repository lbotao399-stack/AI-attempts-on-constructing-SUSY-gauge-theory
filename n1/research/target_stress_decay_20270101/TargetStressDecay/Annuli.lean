import TargetStressDecay.Scales

/-! The high transfer cost is summable after both polynomial energy losses. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def shell (m N j : ℕ) : ℝ := (2:ℝ)^(2*m*(j+1)) / 2^(N*j)

theorem shell_le {m N : ℕ} (h : 2*m < N) (j : ℕ) :
    shell m N j ≤ 2^(2*m) * (1/2:ℝ)^j := by
  unfold shell
  have w := Nat.mul_le_mul_right j h
  have t : 2*m*j+j ≤ N*j := by simpa [Nat.succ_mul] using w
  calc
    _ ≤ (2:ℝ)^(2*m*(j+1)) / 2^(2*m*j+j) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) t)
    _ = _ := by rw [Nat.mul_add, Nat.mul_one, pow_add, pow_add, div_pow, one_pow]; field_simp

theorem shell_sum {m N : ℕ} (h : 2*m < N) :
    Summable (shell m N) ∧ (∑' j, shell m N j) ≤ 2^(2*m)*2 := by
  have p : 0 ≤ (1/2:ℝ) := by norm_num
  have q : (1/2:ℝ) < 1 := by norm_num
  have a := (summable_geometric_of_lt_one p q).mul_left ((2:ℝ)^(2*m))
  have b := Summable.of_nonneg_of_le (fun j => by unfold shell; positivity)
    (shell_le h) a
  refine ⟨b,(b.tsum_le_tsum (shell_le h) a).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_geometric_of_lt_one p q]
  norm_num

theorem shell_positive (m N : ℕ) :
    0 ≤ ∑' j, shell m N j := tsum_nonneg (fun _ => by unfold shell; positivity)

end
end TargetStressDecay

#print axioms TargetStressDecay.shell
#print axioms TargetStressDecay.shell_le
#print axioms TargetStressDecay.shell_sum
#print axioms TargetStressDecay.shell_positive
