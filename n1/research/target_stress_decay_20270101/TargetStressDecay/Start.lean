import TargetStressDecay.Above

/-! One sufficiently small starting value implies geometric decay, while maintaining the previous upper energy estimates. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def threshold (A K : ℝ) : ℝ := max 2 (4 * (A * (1 + 2*K)))

theorem threshold_two (A K : ℝ) : 2 ≤ threshold A K := le_max_left _ _

theorem starting_rate {A K : ℝ} (a : 0 ≤ A) (k : 0 ≤ K) :
    A * (1+2*K) * (101/100 : ℝ)^125 ≤ threshold A K := by
  have u : (101/100 : ℝ)^125 ≤ 4 := by norm_num
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right u (by positivity)).trans (le_max_right _ _)

def schedule (A K : ℝ) (i : ℕ) := threshold A K * (101/100 : ℝ)^i

theorem start_le (A K : ℝ) (i : ℕ) : threshold A K ≤ schedule A K i :=
  le_mul_of_one_le_right (by linarith [threshold_two A K])
    (one_le_pow₀ (by norm_num))

theorem scale_le (A K : ℝ) (i : ℕ) : (2:ℝ)^i ≤ (schedule A K i)^125 := by
  have t : 1 ≤ threshold A K := by linarith [threshold_two A K]
  have u : 2 ≤ (101/100 : ℝ)^125 := by norm_num
  calc
    _ ≤ ((101/100 : ℝ)^125)^i := pow_le_pow_left₀ (by norm_num) u _
    _ = ((101/100 : ℝ)^i)^125 := by rw [← pow_mul,Nat.mul_comm,pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) t) _

theorem bootstrap {B G : ℝ → ℝ} {A K C e E : ℝ} {m : ℕ}
    (a : 0 ≤ A) (k : 0 ≤ K) (c : 1 ≤ C) (f : 5 ≤ m)
    (pos : ∀ y, 0 < y → 0 ≤ B y) (lo : Low B G A e)
    (hi : ∀ y, 0 < y → y ≤ e → Above B C y m → ∀ L : ℝ, 4 ≤ L →
      scaled G 6 (y/2) ≤ K * (L^4 * (scaled B 5 y)^2 + 1/L^21))
    (p : 0 < E) (q : E ≤ e) (bound : Above B C E m)
    (start : scaled B 5 E ≤ 1 / (threshold A K)^125) (i : ℕ) :
    scaled B 5 (E / 2^i) ≤ 1 / (schedule A K i)^125 ∧ Above B C (E / 2^i) m := by
  induction i with
  | zero => simpa [schedule] using And.intro start bound
  | succ i ih =>
    have u : 0 < E / 2^i := by positivity
    have v := (div_le_self p.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i))).trans q
    have j := start_le A K i
    have y := (threshold_two A K).trans j
    have r : 0 < schedule A K i := by linarith
    have g := gain_at a k lo (hi _ u v ih.2) u v y
      (div_nonneg (pos _ u) (by positivity)) ih.1
    have d := g.trans (step_constant r (by norm_num : (0:ℝ) < 101/100)
      ((starting_rate a k).trans j))
    rw [show schedule A K (i+1) = schedule A K i * (101/100) by
      unfold schedule;rw [pow_succ,mul_assoc],pow_succ,← div_div]
    exact ⟨d,next_above c u f ih.2 (d.trans (one_div_le_one_div_of_le
      zero_lt_one (one_le_pow₀ (by linarith)) |>.trans (by norm_num)))⟩

end
end TargetStressDecay

#print axioms TargetStressDecay.threshold
#print axioms TargetStressDecay.threshold_two
#print axioms TargetStressDecay.starting_rate
#print axioms TargetStressDecay.schedule
#print axioms TargetStressDecay.start_le
#print axioms TargetStressDecay.scale_le
#print axioms TargetStressDecay.bootstrap
