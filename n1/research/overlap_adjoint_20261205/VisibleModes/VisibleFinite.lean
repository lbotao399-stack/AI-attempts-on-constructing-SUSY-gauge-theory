import VisibleModes.VisibleFamily

/-! Integrability and the finite probability cost under the actual
sea law. Both use only deterministic bounds on admitted histories. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {s : ActualU1ResidualStage}
    {ι : Type} [Fintype ι] (Y : VisibleFamily s n Ω ι)
local notation "R" => s.reference
local notation "a₀" => s.reference.spacing
local notation "μ" => PositiveHistory.sea s.reference Y.draw.law Y.draw.links s.mass

variable {P : ℝ} (hr : 0 < s.rho) (hp : Y.budget P)
include hr hp

theorem VisibleFamily.bound (ω : Ω) (had : gaugeDensity s.reference.beta (Y.draw.links ω) ≠ 0)
    (S : Finset ℝ) :
    ∑ i, ‖Y.coeff i ω * visible_read s (Y.draw.links ω) (Y.rows i ω) S‖ ≤
      visible_price n P s.rho := by
  let C := (visible_count n : ℝ) * (P^2 / s.rho)^(n/2)
  have hc : 0 ≤ C := by unfold C; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp ω had).1 hc)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (visible_cap s _ had hr _ S P ((hp ω had).2 i)) (norm_nonneg _)

theorem VisibleFamily.max_weight :
    ∀ᵐ ω ∂μ, Y.weight ω ≤ visible_price n P s.rho := by
  filter_upwards [PositiveHistory.stage_admitted s Y.draw.law Y.draw.links Y.draw.measurable]
    with ω had
  exact Y.bound hr hp ω had (heights R (Y.draw.links ω))

theorem VisibleFamily.max_low (b : ℝ) :
    ∀ᵐ ω ∂μ, ‖Y.low b ω‖ ≤ visible_price n P s.rho := by
  filter_upwards [PositiveHistory.stage_admitted s Y.draw.law Y.draw.links Y.draw.measurable]
    with ω had
  exact (norm_sum_le _ _).trans (Y.bound hr hp ω had
    ((heights R (Y.draw.links ω)).filter fun t => Real.sqrt t < a₀*b))

theorem VisibleFamily.finite_weight : Integrable Y.weight μ := by
  letI := Y.draw.weighted s.mass (residual_mass_pos s hr)
  refine (integrable_const (visible_price n P s.rho)).mono'
    Y.weight_borel.aestronglyMeasurable ?_
  filter_upwards [Y.max_weight hr hp] with ω h
  rw [Real.norm_of_nonneg (Y.nonneg ω)]
  exact h

theorem VisibleFamily.finite_source : Integrable Y.source μ :=
  (Y.finite_weight hr hp).mono' Y.source_borel.aestronglyMeasurable
    (Eventually.of_forall Y.dominates)

theorem VisibleFamily.finite_low (b : ℝ) : Integrable (Y.low b) μ := by
  letI := Y.draw.weighted s.mass (residual_mass_pos s hr)
  exact (integrable_const (visible_price n P s.rho)).mono'
    (Y.low_borel b).aestronglyMeasurable (Y.max_low hr hp b)

#print axioms XuGap.VisibleFamily.bound
#print axioms XuGap.VisibleFamily.max_weight
#print axioms XuGap.VisibleFamily.max_low
#print axioms XuGap.VisibleFamily.finite_weight
#print axioms XuGap.VisibleFamily.finite_source
#print axioms XuGap.VisibleFamily.finite_low
end XuGap
