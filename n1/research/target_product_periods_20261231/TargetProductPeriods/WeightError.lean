import TargetProductPeriods.WeightResidual

/-! The limiting vacuum can replace the actual denominator in the compensated error. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

variable {P : Path c N a β Z} {w : ℕ → ℕ → ℂ} {Δ : ℕ → ℂ}

theorem relative_scale {r A D z : ℂ} (hr : r ≠ 0) {ε : ℝ} :
    ‖r*A - z*(r*D)‖ < ε * ‖r*D‖ ↔ ‖A-z*D‖ < ε * ‖D‖ := by
  rw [mul_left_comm z,← mul_sub,norm_mul,norm_mul,mul_left_comm ε]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hr)

theorem WeightedErrors.marked (H : WeightedErrors G j P w Δ) (h : VacuumLimit P w Δ) :
    MarkedErrors G j P := by
  intro k hk l hw u hu ε he
  filter_upwards [h,H k hk l hw u hu (ε/4) (by positivity)] with m hm ha
  filter_upwards [weighted_error hm.2 hm.1 he ha,norm_sandwich hm.1 hm.2] with n hn h'
  have ht := (half_pos (norm_pos_iff.mpr hm.1)).trans h'.1
  exact (relative_scale (left_ne_zero_of_mul (norm_pos_iff.mp ht))).mp hn

theorem MarkedErrors.weighted (H : MarkedErrors G j P) (h : VacuumLimit P w Δ) :
    WeightedErrors G j P w Δ := by
  intro k hk l hw u hu ε he
  filter_upwards [h,H k hk l hw u hu (ε/4) (by positivity)] with m hm ha
  apply unweighted_error hm.2 hm.1 he
  filter_upwards [ha,norm_sandwich hm.1 hm.2] with n hn h'
  have ht := (half_pos (norm_pos_iff.mpr hm.1)).trans h'.1
  exact (relative_scale (left_ne_zero_of_mul (norm_pos_iff.mp ht))).mpr hn

end
end TargetReconstruction.UniformOrder
