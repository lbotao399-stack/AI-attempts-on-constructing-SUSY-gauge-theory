import ChargeLimit.StationClassical
import ChargeLimit.StationCrossing

/-! Uniform absolute localization of the true coarse Hessian, for both the classical chart and admissible smooth cutoff perturbations. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

open scoped ContDiff

theorem locality :
    ∃ M D q : ℝ, 0 < M ∧ 0 < D ∧ 0 < q ∧ q < 1 ∧ ∀ (N : ℕ+) (s : ℝ)
      (A : Tree.Links N), |s| ≤ L.radius → ‖A‖ < L.margin →
        ContDiffAt ℝ ∞ (L.lift s) A ∧ ContDiffAt ℝ ∞ (L.reduced s) A ∧
        ContDiffAt ℝ ω (L.lift 0) A ∧ ContDiffAt ℝ ω (L.reduced 0) A ∧
        ∀ i : Coarse N, L.coarseRow s A i Finset.univ ≤ M ∧
          ∀ n : ℕ, L.coarseRow s A i (distant i (n+2)) ≤ D * q^n := by
  obtain ⟨D,hD,h⟩ := L.exponential
  refine ⟨L.scale*(1+L.K),L.scale*(D*L.K),L.decay,mul_pos L.scale_pos (add_pos one_pos L.K_pos),
    mul_pos L.scale_pos (mul_pos hD L.K_pos),L.decay_pos,L.decay_lt,?_⟩
  intro N s A hs ha
  refine ⟨L.smooth_lift hs ha,L.differentiable hs ha,L.analytic_lift ha,
    L.analytic_reduced ha,fun i => ⟨L.coarse_row hs ha i,?_⟩⟩
  intro n
  apply (L.coarse_tail hs ha i n).trans
  rw [mul_assoc L.scale (D*L.K),mul_right_comm D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h n) L.K_pos.le) L.scale_pos.le

end Bounds

end ChargeLimit.Chart
