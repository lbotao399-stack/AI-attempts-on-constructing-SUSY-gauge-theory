import ResidualLaw.SeaStrength

/-! Exact second moment from the original ordered two-field source.
The factor (1+m)/m is regular at the unit-mass endpoint. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure ActualFiniteSU2OverlapU01 PositiveHistory
set_option maxHeartbeats 3800000
set_option maxRecDepth 6100
variable {Ω : Type*} [MeasurableSpace Ω]
    (s : ActualU1ResidualStage) (μ : Measure Ω)
    (links : Ω → s.reference.gaugeConfig) (hl : Measurable links)
local notation "R" => s.reference
local notation "ν" => sea s.reference μ links s.mass

open OriginalMeasure.Occupied
open scoped ENNReal

variable (hr : 0 < s.rho) (l : Ω → Line s.reference.geometry.n)

def sea_original_pair (ω : Ω) : ℝ :=
  ((gaugeDensity s.reference.beta (links ω):ℂ) *
    fieldKet (links ω) s.mass ((l ω).put 1) / s.Z).re

theorem sea_square_power {n : ℕ} (x : Slot n → ℂ) : rowSize x ^ 2 = rowPower x := by
  simp only [sea_size_sq,rowPower,Complex.normSq_eq_norm_sq]

omit [MeasurableSpace Ω] in
include hr in
theorem sea_original_pair_eq (ω : Ω) :
    sea_original_pair s links l ω = historyWeight R links s.mass ω •
      (s.mass / (1+s.mass) * (strength s links (fun w => (l w).row) ω ^ 2 - rowSize (l ω).row ^ 2)) := by
  have hm := residual_mass_pos s hr
  have h1 : 0 < 1+s.mass := by positivity
  have e := congrArg Complex.re
    (sea_pair_physical R hm s.mass_le_one (fun _ => l ω) (links ω))
  rw [Complex.ofReal_re,sea_pair_weight] at e
  change sea_original_pair s links l ω =
    sea_weight R s.mass (links ω) * (s.mass / (1+s.mass) *
      (rowSize ((l ω).row ᵥ* (massive (links ω) s.mass)⁻¹)^2 - rowSize (l ω).row^2))
  rw [show sea_original_pair s links l ω = _ from e.symm]
  by_cases h : gaugeDensity s.reference.beta (links ω) = 0
  · simp [sea_weight_zero R _ _ h]
  rw [row_conversion _ _ _ h hm,add_sub_cancel_left,sea_square_power]
  unfold PositiveHistory.centered sea_K
  field_simp
  ring

omit [MeasurableSpace Ω] in
include hr in
theorem sea_original_pair_nonneg (ω : Ω) : 0 ≤ sea_original_pair s links l ω := by
  have hm := residual_mass_pos s hr
  have e := congrArg Complex.re
    (sea_pair_physical R hm s.mass_le_one (fun _ => l ω) (links ω))
  rw [Complex.ofReal_re] at e
  rw [show sea_original_pair s links l ω = _ from e.symm]
  exact mul_nonneg (sub_nonneg.mpr s.mass_le_one)
    (sea_pair_nonnegative R hm s.mass_le_one (fun _ => l ω) (links ω))

include hl hr in
theorem sea_weighted_integrable {f : Ω → ℝ} (h : Integrable f ν) :
    Integrable (fun ω => historyWeight R links s.mass ω • f ω) μ := by
  have a : Measurable (historyWeight R links s.mass) :=
    ((mass_weight_continuous _ _).measurable.comp hl).div_const _
  rw [sea,integrable_withDensity_iff_integrable_smul' a.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  refine h.congr (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (history_nonnegative R links s.mass (residual_mass_pos s hr) ω)]

variable (hp : Measure.map links μ = linkMeasure s.reference.geometry.n)
    (hv : Measurable fun ω => (l ω).row)
    {A : ℝ} (bound : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      rowSize (l ω).row ≤ A)

include hl hr hp hv bound in
theorem sea_exact_moment :
    Integrable (sea_original_pair s links l) μ ∧
    (∫ ω, strength s links (fun w => (l w).row) ω ^ 2 ∂ν) =
      (∫ ω, rowSize (l ω).row ^ 2 ∂ν) +
        (1+s.mass)/s.mass * (∫ ω, sea_original_pair s links l ω ∂μ) := by
  have ha := sea_history_strength s μ links hl hp hr _ hv bound
  have hb := (sea_history_size_integral s μ links hl hp hr _ hv bound).1
  have hc := (ha.sub hb).const_mul (s.mass/(1+s.mass))
  constructor
  · refine (sea_weighted_integrable s μ links hl hr hc).congr ?_
    exact Eventually.of_forall fun ω => (sea_original_pair_eq s links hr l ω).symm
  · have hm := residual_mass_pos s hr
    have e := sea_integral R μ links s.mass hl hm (fun ω =>
      s.mass / (1+s.mass) * (strength s links (fun w => (l w).row) ω ^ 2 - rowSize (l ω).row ^ 2))
    simp_rw [sea_original_pair_eq s links hr l,← e,integral_const_mul,integral_sub ha hb]
    have h1 : 0 < 1+s.mass := by positivity
    field_simp
    ring

#print axioms XuGap.sea_original_pair
#print axioms XuGap.sea_square_power
#print axioms XuGap.sea_original_pair_eq
#print axioms XuGap.sea_original_pair_nonneg
#print axioms XuGap.sea_weighted_integrable
#print axioms XuGap.sea_exact_moment
end XuGap
