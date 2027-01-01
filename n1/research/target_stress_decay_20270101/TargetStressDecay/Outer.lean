import TargetStressDecay.Intermediates
import TargetStressDecay.Growth
import TargetStressDecay.Annuli

/-! Separation of the large test from the inner band enters only at the two ends of the commutator. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {R : Type*} [NormedRing R]

def tail (B : ℝ → ℝ) (b E L : ℝ) (N j : ℕ) :=
  b * (L/E)^4 / (L * 2^j)^N * B (level E (j+1))

structure Test (P K : ℝ → R) (B : ℝ → ℝ) (a b E L : ℝ) (N : ℕ) : Prop where
  window : Compress P K
  start : ‖K E‖ ≤ a * (L/E)^4 * B E
  forward : ∀ j,
    ‖P (E/2) * K (level E (j+1)) * (1-P (level E j))‖ ≤ tail B b E L N j
  reverse : ∀ j,
    ‖(1-P (level E j)) * K (level E (j+1)) * P (E/2)‖ ≤ tail B b E L N j

def trunc (P K D : ℝ → R) (E : ℝ) (j : ℕ) :=
  bracket (P (E/2)) (K (level E j)) (D (level E j))

theorem starting {P K D : ℝ → R} {B : ℝ → ℝ} {a b E L : ℝ} {N : ℕ}
    (c : Cuts P) (p : 0 < E) (t : Test P K B a b E L N) (d : ‖D E‖ ≤ B E) :
    ‖trunc P K D E 0‖ ≤ (2*a) * (L/E)^4 * B E^2 := by
  simp only [trunc, level, pow_zero, mul_one]
  exact (bound_bracket (c.bound _ (by positivity)) t.start d).trans_eq (by ring)

theorem adjacent {P K D : ℝ → R} {B : ℝ → ℝ} {a b E L : ℝ} {N : ℕ}
    (c : Cuts P) (p : 0 < E) (t : Test P K B a b E L N) (d : Compress P D)
    (h : ∀ x, 0 < x → ‖D x‖ ≤ B x) (j : ℕ) :
    ‖trunc P K D E (j+1) - trunc P K D E j‖ ≤
      2 * tail B b E L N j * B (level E (j+1)) := by
  have u : 0 < E/2 := by positivity
  have v : E/2 ≤ level E j := (show E/2 ≤ E by linarith).trans (level_upper j p)
  unfold trunc
  rw [refine_bracket c t.window d u v (level_step _ p)]
  exact bound_step (c.bound _ u) (t.forward j) (t.reverse j)
    (h _ (p.trans_le (level_upper _ p)))

theorem adjacent_scale {B : ℝ → ℝ} {b C E L : ℝ} {m N : ℕ}
    (u : 0 ≤ b) (p : 0 < E) (q : 0 < L) (v : ∀ x, 0 < x → 0 ≤ B x)
    (h : ∀ j, B (level E j) ≤ C * E^5 * 2^(m*j)) (j : ℕ) :
    2 * tail B b E L N j * B (level E (j+1)) ≤
      ((2*b*C^2) * (L/E)^4 * E^10 / L^N) * shell m N j := by
  unfold tail shell
  calc
    _ = 2 * (b * (L/E)^4 / (L * 2^j)^N) * B (level E (j+1))^2 := by ring
    _ ≤ 2 * (b * (L/E)^4 / (L * 2^j)^N) * (C * E^5 * 2^(m*(j+1)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v _ (p.trans_le (level_upper _ p)))
        (h _) _) (by positivity)
    _ = _ := by
      rw [mul_pow L (2^j), ← pow_mul, Nat.mul_comm j N,
        Nat.mul_assoc 2 m (j+1),Nat.mul_comm 2 (m*(j+1)),pow_mul 2 (m*(j+1))]
      ring

end
end TargetStressDecay

#print axioms TargetStressDecay.tail
#print axioms TargetStressDecay.Test
#print axioms TargetStressDecay.trunc
#print axioms TargetStressDecay.starting
#print axioms TargetStressDecay.adjacent
#print axioms TargetStressDecay.adjacent_scale
