import ResidualLaw.SeaFlagBorel
import PositiveHistory.SeaLimit

/-! Bounded measurable rows have integrable inverse-row second
moments on the original massive history. No eigenvalue margin
beyond positive sea mass is required. -/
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

theorem sea_size_sq {n : ℕ} (x : Slot n → ℂ) :
    rowSize x ^ 2 = ∑ i, ‖x i‖^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem sea_size_difference {n : ℕ} (x y : Slot n → ℂ) {A : ℝ}
    (hx : rowSize x ≤ A) (hy : rowSize y ≤ A) :
    rowSize (x-y) ≤ 2*A := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) ((size_nonneg x).trans hx))
  calc
    _ ≤ 2 * (rowSize x ^ 2 + rowSize y ^ 2) := by
      rw [sea_size_sq,sea_size_sq,sea_size_sq,← sum_add_distrib,mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [Pi.sub_apply]
      have a := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x i) (y i)) 2
      nlinarith [sq_nonneg (‖x i‖-‖y i‖)]
    _ ≤ _ := by
      nlinarith [pow_le_pow_left₀ (size_nonneg _) hx 2,pow_le_pow_left₀ (size_nonneg _) hy 2]

theorem sea_history_size {n : ℕ} {x : Ω → Slot n → ℂ} (hx : Measurable x) :
    Measurable fun ω => rowSize (x ω)^2 := by
  simp_rw [sea_size_sq]
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_iff.mp hx i).norm.pow_const 2

variable (hp : Measure.map links μ = linkMeasure s.reference.geometry.n)
    (hr : 0 < s.rho) (v : Ω → s.reference.slots → ℂ) (hv : Measurable v)
    {A : ℝ} (bound : ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 → rowSize (v ω) ≤ A)

include hl hv in
theorem sea_strength_borel :
    AEStronglyMeasurable (fun ω => strength s links v ω ^ 2) ν := by
  have a := sea_history_vec R hv
    (A := fun ω => (sea_mass_extension R s.mass (links ω))⁻¹)
    (fun i j => (sea_inverse_borel R s.mass i j).comp hl)
  refine (sea_history_size a).aestronglyMeasurable.congr ?_
  filter_upwards [stage_admitted s μ links hl] with ω h
  rw [sea_mass_active R s.mass (links ω) h]
  rfl

include hl hp hr hv bound in
theorem sea_history_strength :
    Integrable (fun ω => strength s links v ω ^ 2) ν := by
  letI := stage_probability s μ links hl hp hr
  have hm := residual_mass_pos s hr
  refine (integrable_const ((A/s.mass)^2)).mono' (sea_strength_borel s μ links hl v hv) ?_
  filter_upwards [stage_admitted s μ links hl] with ω h
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (size_nonneg _)
    ((inverse_cap _ _ _ h hm s.mass_le_one (v ω)).trans
      (div_le_div_of_nonneg_right (bound ω h) hm.le)) 2

include hl hp hr hv bound in
theorem sea_history_size_integral :
    Integrable (fun ω => rowSize (v ω)^2) ν ∧
      (∫ ω, rowSize (v ω)^2 ∂ν) ≤ A^2 := by
  letI := stage_probability s μ links hl hp hr
  have e : ∀ᵐ ω ∂ν, rowSize (v ω)^2 ≤ A^2 := by
    filter_upwards [stage_admitted s μ links hl] with ω h
    exact pow_le_pow_left₀ (size_nonneg _) (bound ω h) 2
  have k : Integrable (fun ω => rowSize (v ω)^2) ν := by
    refine (integrable_const (A^2)).mono' (sea_history_size hv).aestronglyMeasurable ?_
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using e
  exact ⟨k,by simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono_ae k (integrable_const (A^2)) e⟩

#print axioms XuGap.sea_size_sq
#print axioms XuGap.sea_size_difference
#print axioms XuGap.sea_history_size
#print axioms XuGap.sea_strength_borel
#print axioms XuGap.sea_history_strength
#print axioms XuGap.sea_history_size_integral
end XuGap
