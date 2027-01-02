import TargetLocalNoise.Scheduled

/-! Extraction on the whole closed unit ball without differentiating its good-set indicator. Centering preserves the bound, even at order zero. -/

namespace TargetLocalNoise
noncomputable section
open Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℂ} {u : ℝ}
def centered (F : E → ℂ) := F - fun _ => F 0

def Priced (F : E → ℂ) (u : ℝ) : Prop :=
  ContDiffOn ℝ 6 F (closedBall 0 1) ∧
    ∀ k : ℕ, k ≤ 6 → ∀ x : E, ‖x‖ ≤ 1 →
      ‖iteratedFDerivWithin ℝ k F (closedBall 0 1) x‖ ≤ u

theorem physical_domain (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    UniqueDiffOn ℝ (closedBall (0:E) 1) := by
  rw [← closure_ball 0 one_ne_zero]
  exact unit_unique E

theorem Priced.scalar (h : Priced F u) : ‖F 0‖ ≤ u := by
  simpa only [norm_iteratedFDerivWithin_zero] using h.2 0 (by decide) 0 (by simp)

theorem Priced.shift (h : Priced F u) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖centered F x‖ ≤ u * ‖x‖ := by
  have hD : ∀ y ∈ closedBall (0:E) 1, ‖fderivWithin ℝ F (closedBall 0 1) y‖ ≤ u := by
    intro y hy
    rw [← norm_iteratedFDerivWithin_one F (physical_domain E y hy)]
    exact h.2 1 (by decide) y (mem_closedBall_zero_iff.mp hy)
  have hp := (convex_closedBall (0:E) 1).norm_image_sub_le_of_norm_fderivWithin_le
    (h.1.differentiableOn (by norm_num)) hD (mem_closedBall_self (by norm_num))
      (mem_closedBall_zero_iff.mpr hx)
  simpa only [centered,Pi.sub_apply,sub_zero] using hp

theorem Priced.center (h : Priced F u) : Priced (centered F) u := by
  refine ⟨h.1.sub contDiffOn_const,fun k hk x hx => ?_⟩
  by_cases hz : k = 0
  · subst k
    rw [norm_iteratedFDerivWithin_zero]
    exact (h.shift hx).trans (mul_le_of_le_one_right ((norm_nonneg _).trans h.scalar) hx)
  have e := mem_closedBall_zero_iff.mpr hx
  have hf : ContDiffWithinAt ℝ k F (closedBall 0 1) x :=
    (h.1 x e).of_le (by exact_mod_cast hk)
  rw [centered,iteratedFDerivWithin_sub_apply hf contDiffWithinAt_const (physical_domain E) e,
    iteratedFDerivWithin_const_of_ne hz,Pi.zero_apply,sub_zero]
  exact h.2 k hk x hx

theorem extract (h : Priced F u) (χ : E → ℂ) :
    ‖F 0‖ ≤ u ∧ Priced (centered F) u ∧ centered F 0 = 0 ∧ ∀ x,
      χ x * F x = F 0 + χ x * centered F x - (1-χ x) * F 0 ∧
      ‖(1-χ x) * F 0‖ ≤ ‖1-χ x‖ * u := by
  refine ⟨h.scalar,h.center,by simp [centered],fun x => ⟨?_,?_⟩⟩
  · simp only [centered,Pi.sub_apply]
    ring
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left h.scalar (norm_nonneg _)

end
end TargetLocalNoise

#print axioms TargetLocalNoise.centered
#print axioms TargetLocalNoise.Priced
#print axioms TargetLocalNoise.physical_domain
#print axioms TargetLocalNoise.Priced.scalar
#print axioms TargetLocalNoise.Priced.shift
#print axioms TargetLocalNoise.Priced.center
#print axioms TargetLocalNoise.extract
