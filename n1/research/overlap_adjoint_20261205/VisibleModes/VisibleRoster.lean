import VisibleModes.VisiblePlateau
import VisibleModes.VisibleSubtract

/-! Keep one roster of ordered lists and one probability law.
Scalar combinations act on the outside of a whole list. -/
noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {s : ActualU1ResidualStage}
    {ι : Type} [Fintype ι] (Y : VisibleFamily s n Ω ι)
variable {d : ℕ}
local notation "Panel" => Matrix (Fin d → Fin 3) (Fin d → Fin 3) ℂ

def VisibleFamily.reweight (z : ι → ℂ) : VisibleFamily s n Ω ι where
  draw := Y.draw
  rows := Y.rows
  coeff := fun i ω => z i * Y.coeff i ω
  measurable := Y.measurable
  cm := fun i => measurable_const.mul (Y.cm i)

theorem VisibleFamily.reweight_budget (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    {P : ℝ} (hp : Y.budget P) : (Y.reweight z).budget P := by
  intro ω ha
  obtain ⟨hc,hr⟩ := hp ω ha
  refine ⟨le_trans (Finset.sum_le_sum fun i _ => ?_) hc,hr⟩
  change ‖z i * Y.coeff i ω‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hz i)

theorem VisibleFamily.reweight_cap (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (ω : Ω) : (Y.reweight z).weight ω ≤ Y.weight ω := by
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [VisibleFamily.reweight,mul_assoc,norm_mul]
  exact mul_le_of_le_one_left (by positivity) (hz i)

def VisibleFamily.error (b : ℝ) (ω : Ω) :=
  ∑ i, ‖Y.coeff i ω * (visible_full s (Y.draw.links ω) (Y.rows i ω) -
    visible_low s (Y.draw.links ω) (Y.rows i ω) b)‖

theorem VisibleFamily.reweight_error (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (b : ℝ) (ω : Ω) :
    ‖(Y.reweight z).source ω - (Y.reweight z).low b ω‖ ≤ Y.error b ω := by
  rw [VisibleFamily.source,VisibleFamily.low,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  simp only [VisibleFamily.reweight,← mul_sub,mul_assoc,norm_mul]
  exact mul_le_of_le_one_left (by positivity) (hz i)

theorem VisibleFamily.finite_error (hr : 0 < s.rho) {P : ℝ} (hp : Y.budget P) (b : ℝ) :
    Integrable (Y.error b) Y.seaLaw := by
  letI : IsProbabilityMeasure Y.seaLaw := Y.draw.weighted s.mass (residual_mass_pos s hr)
  have m : Measurable (Y.error b) := Finset.measurable_sum _ fun i _ =>
    ((Y.cm i).mul ((visible_full_borel s Y.draw (Y.rows i) (Y.measurable i)).sub
      (visible_low_borel s Y.draw (Y.rows i) (Y.measurable i) b))).norm
  refine (integrable_const (visible_price n P s.rho + visible_price n P s.rho)).mono'
    m.aestronglyMeasurable ?_
  filter_upwards [PositiveHistory.stage_admitted s Y.draw.law Y.draw.links Y.draw.measurable]
    with ω had
  rw [Real.norm_of_nonneg (show 0 ≤ Y.error b ω from Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  refine le_trans ?_ (add_le_add (Y.bound hr hp ω had (heights s.reference (Y.draw.links ω)))
    (Y.bound hr hp ω had ((heights s.reference (Y.draw.links ω)).filter fun t =>
      Real.sqrt t < s.reference.spacing*b)))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [mul_sub]; exact norm_sub_le _ _

#print axioms XuGap.VisibleFamily.reweight
#print axioms XuGap.VisibleFamily.reweight_budget
#print axioms XuGap.VisibleFamily.reweight_cap
#print axioms XuGap.VisibleFamily.error
#print axioms XuGap.VisibleFamily.reweight_error
#print axioms XuGap.VisibleFamily.finite_error
end XuGap
