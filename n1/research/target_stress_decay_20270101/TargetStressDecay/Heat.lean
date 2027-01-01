import TargetStressDecay.Windows
import TargetStressDecay.Exponential

/-! Left and right heat factors can differ, subject to their respective spectral tail bounds. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {R : Type*} [NormedRing R]

structure Heat (P : ℝ → R) (r : ℝ) (L U : R) : Prop where
  left : ‖L‖ ≤ 1
  right : ‖U‖ ≤ 1
  aboveLeft : ∀ E, 0 < E → ‖L - L * P E‖ ≤ Real.exp (-(r*E))
  aboveRight : ∀ E, 0 < E → ‖U - P E * U‖ ≤ Real.exp (-(r*E))

def sandwich (T : ℝ → R) (r : ℝ) (L U : R) (j : ℕ) :=
  L * T (2^j / r) * U

theorem two_sides {P T : ℝ → R} {r : ℝ} {L U : R} (cuts : Cuts P)
    (c : Compress P T) (h : Heat P r L U) {x y : ℝ} (p : 0 < x) (q : x ≤ y) :
    ‖L * T y * U - L * T x * U‖ ≤ 2 * Real.exp (-(r*x)) * ‖T y‖ := by
  have f := h.aboveLeft x p
  have g := h.aboveRight x p
  have d := (norm_cut_left (X := P x) h.left).trans (cuts.bound x p)
  rw [← c x y p q,show L * T y * U - L * (P x * T y * P x) * U =
    (L - L * P x) * T y * U + L * P x * (T y * (U - P x * U)) by noncomm_ring]
  apply (norm_add_le _ _).trans
  have a := (norm_cut_right (X := (L - L * P x) * T y) h.right).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right f (norm_nonneg _)))
  have b := (norm_cut_left (X := T y * (U - P x * U)) d).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left g (norm_nonneg _)))
  exact (add_le_add a b).trans_eq (by ring)

theorem heat_step {P T : ℝ → R} {r C : ℝ} {L U : R} {k m : ℕ}
    (cuts : Cuts P) (c : Compress P T) (h : Heat P r L U) (s : 1 ≤ r)
    (a : 0 ≤ C) (bound : ∀ x, 0 < x → ‖T x‖ ≤ C * x^k * (1+x)^m) (j : ℕ) :
    ‖sandwich T r L U (j+1) - sandwich T r L U j‖ ≤
      C * decayConstant k m / r^k / 2^j := by
  have t : 0 < r := by linarith
  have w := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)
  unfold sandwich
  rw [pow_succ' (2:ℝ)]
  have l : (2:ℝ)^j/r ≤ 2*2^j/r :=
    div_le_div_of_nonneg_right (by linarith) t.le
  have z := two_sides cuts c h (by positivity) l
  rw [mul_div_cancel₀ _ t.ne'] at z
  exact z.trans ((mul_le_mul_of_nonneg_left (bound _ (by positivity))
    (by positivity)).trans (decay_step w s a _ _))

theorem heat_start {T : ℝ → R} {P : ℝ → R} {r C : ℝ} {L U : R} {k m : ℕ}
    (h : Heat P r L U) (s : 1 ≤ r)
    (a : 0 ≤ C) (bound : ∀ x, 0 < x → ‖T x‖ ≤ C * x^k * (1+x)^m) :
    ‖sandwich T r L U 0‖ ≤ C * 2^m / r^k := by
  have t : 0 < r := by linarith
  unfold sandwich
  rw [pow_zero]
  exact (norm_cut_right h.right).trans ((norm_cut_left h.left).trans
    ((bound _ (by positivity)).trans (decay_start s a k m)))

end
end TargetStressDecay

#print axioms TargetStressDecay.Heat
#print axioms TargetStressDecay.sandwich
#print axioms TargetStressDecay.two_sides
#print axioms TargetStressDecay.heat_step
#print axioms TargetStressDecay.heat_start
