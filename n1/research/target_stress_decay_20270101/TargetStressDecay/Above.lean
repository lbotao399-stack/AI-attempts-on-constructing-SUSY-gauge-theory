import TargetStressDecay.Bands

/-! A bound on the levels above one energy. No energies below that starting scale enter this test. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def Above (B : ℝ → ℝ) (C E : ℝ) (m : ℕ) :=
  ∀ j, B (level E j) ≤ C * E^5 * 2^(m*j)

theorem next_above {B : ℝ → ℝ} {C E : ℝ} {m : ℕ}
    (c : 1 ≤ C) (p : 0 < E) (k : 5 ≤ m) (z : Above B C E m)
    (v : scaled B 5 (E/2) ≤ 1) : Above B C (E/2) m := by
  have y : 0 < C := zero_lt_one.trans_le c
  intro j
  cases j with
  | zero =>
    simp only [level, Nat.mul_zero, pow_zero, mul_one]
    exact (div_le_iff₀ (by positivity)).mp (v.trans c)
  | succ j =>
    have eq : level (E/2) (j+1) = level E j := by unfold level; rw [pow_succ];ring
    rw [eq]
    apply (z j).trans
    rw [Nat.mul_succ,pow_add,div_pow]
    calc
      _ = C * (E^5 / 2^5) * (2^(m*j) * 2^5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) k) (by positivity)) (by positivity)

def atCost (a b C : ℝ) (m : ℕ) := highCost (2*a) (2*b*C^2) m

theorem atCost_nonneg {a b C : ℝ} {m : ℕ} (h : 0 ≤ a) : 0 ≤ atCost a b C m :=
  high_cost_nonneg (by positivity) _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Op" => H →L[ℂ] H
variable {η : Type*} [Fintype η] [Nonempty η]

theorem at_energy {P : ℝ → Op} {B : ℝ → ℝ} {G : η → ℝ → Op}
    {a b C E : ℝ} {N m : ℕ}
    (cuts : Cuts P) (v : ∀ x, 0 < x → 0 ≤ B x) (u : 0 ≤ a) (w : 0 ≤ b)
    (p : 0 < E) (h : Above B C E m) (s : 2*m < N) (n : 24 < N)
    (loc : ∀ L, 4 ≤ L → ∀ i, LocalAction P B (G i (E/2)) a b E L N)
    (L : ℝ) (l : 4 ≤ L) : scaled (height G) 6 (E/2) ≤
      atCost a b C m * (L^4 * (scaled B 5 E)^2 + 1/L^21) := by
  obtain ⟨k,rfl⟩ : ∃ k, N = k+4 := ⟨N-4,by omega⟩
  have q : 0 < L := by linarith
  have e := height_le fun i => point cuts v u w p q h s (loc L l i)
  have r := summed_at (G := height G) (B := B) (a := 2*a) (b := 2*b*C^2)
    (E := E) (L := L) e (by positivity) s p l
  exact r.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (one_div_le_one_div_of_le (pow_pos q 21)
      (pow_le_pow_right₀ (by linarith : 1 ≤ L) (show 21 ≤ k by omega))) _)
    (atCost_nonneg u))

end
end TargetStressDecay

#print axioms TargetStressDecay.Above
#print axioms TargetStressDecay.next_above
#print axioms TargetStressDecay.atCost
#print axioms TargetStressDecay.atCost_nonneg
#print axioms TargetStressDecay.at_energy
