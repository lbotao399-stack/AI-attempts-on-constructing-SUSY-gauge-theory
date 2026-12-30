import ScalarCentering.Scalar

namespace ScalarCentering

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {m : ℕ} {a b ρ A D : ℝ} {c : Density m E G}

/-- The required part of the one-root input: unit tests at the physical
resolution, sampled only after the Lipschitz test has been imposed. -/
def OneRoot (a b ρ A : ℝ) (c : Density m E G) : Prop :=
  ∀ g : Point → E, OnTorus a g → (∀ x, ‖g x‖ ≤ 1) →
    (∀ x y, ρ * ‖g y - g x‖ ≤ ‖y - x‖) → ‖root b c g‖ ≤ A

theorem root_smul (d : ℝ) (g : Point → E) :
    root b c (fun x => d • g x) = d • root b c g := by
  simp only [root, map_smul, ← Finset.smul_sum]
  rw [smul_comm]

theorem scaled_root (h : OneRoot a b ρ A c) (hD : 0 ≤ D)
    {g : Point → E} (hp : OnTorus a g) (hs : ∀ x, ‖g x‖ ≤ D)
    (hl : ∀ x y, ρ * ‖g y - g x‖ ≤ D * ‖y - x‖) :
    ‖root b c g‖ ≤ A * D := by
  rcases hD.eq_or_lt with hz | hpos
  · subst D
    have he : g = fun _ => 0 := funext fun x => norm_le_zero_iff.mp (hs x)
    simp [he, root]
  have hnorm (z : E) : ‖D⁻¹ • z‖ = D⁻¹ * ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  have hb : ‖root b c (fun x => D⁻¹ • g x)‖ ≤ A := by
    apply h
    · intro x i
      exact congrArg (fun v => D⁻¹ • v) (hp x i)
    · intro x
      rw [hnorm, inv_mul_le_iff₀ hpos, mul_one]
      exact hs x
    · intro x y
      rw [← smul_sub, hnorm, mul_left_comm, inv_mul_le_iff₀ hpos]
      exact hl x y
  rwa [root_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_le_iff₀ hpos, mul_comm D] at hb

theorem root_constant (h : OneRoot a b ρ A c) (v : E) :
    ‖root b c (fun _ => v)‖ ≤ A * ‖v‖ := by
  refine scaled_root h (norm_nonneg _) (fun _ _ => rfl) (fun _ => le_rfl) ?_
  intro x y
  simp only [sub_self, norm_zero, mul_zero]
  exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem packet_cost {n : ℕ} [NeZero n] [NeZero m] (hab : a = m * b)
    (ha : 0 < a) (hρ : 0 ≤ ρ) (h : OneRoot a b ρ A c)
    {f : Point → E} (hp : OnTorus (n * a) f) {B : ℝ} (hB : 0 ≤ B)
    (hv : Variation a B (gridSum n a f)) :
    ‖root b c (centered n m a b f)‖ ≤ A * (B * (a + ρ)) := by
  refine scaled_root h (by positivity) (center_period hp) ?_ ?_
  · intro x
    exact (center_sup hab hB hv x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hρ) hB)
  · intro x y
    apply le_trans (mul_le_mul_of_nonneg_left (center_lip hB hv x y) hρ)
    rw [← mul_assoc, mul_comm ρ B]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha.le) hB) (norm_nonneg _)

end ScalarCentering

#print axioms ScalarCentering.root_smul
#print axioms ScalarCentering.scaled_root
#print axioms ScalarCentering.root_constant
#print axioms ScalarCentering.packet_cost
