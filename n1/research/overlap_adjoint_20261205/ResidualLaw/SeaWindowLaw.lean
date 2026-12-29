import ResidualLaw.SeaDraw

/-! Measurability of the absolute low sum, including an atom at
the original origin. A direct bound needs only deterministic row
sizes. It costs two powers of the inverse physical mass. -/
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped Matrix BigOperators
namespace XuGap
open OriginalMeasure ActualFiniteSU2OverlapU01 PositiveHistory
open OriginalMeasure.Occupied hiding heights
set_option maxHeartbeats 3800000
set_option maxRecDepth 6100
variable {Ω : Type*} [MeasurableSpace Ω]
    {s : ActualU1ResidualStage} {d : ℕ} {L θ : ℝ}

variable (D : SeaDraw s.reference Ω)
local notation "ν" => sea s.reference D.law D.links s.mass
variable (v u : Ω → s.reference.slots → ℂ) (bv : Measurable v) (bu : Measurable u)
    (hv : ∀ ω, v ω ᵥ* chir = -(v ω)) (hu : ∀ ω, u ω ᵥ* chir = u ω)
    {P κ : ℝ} (hk : 0 ≤ κ)
    (fv : ∀ ω, gaugeDensity s.reference.beta (D.links ω) ≠ 0 →
      rowSize (v ω) ≤ Real.sqrt s.reference.spacing * P)
    (fu : ∀ ω, gaugeDensity s.reference.beta (D.links ω) ≠ 0 →
      rowSize (u ω) ≤ Real.sqrt s.reference.spacing * P)
    (hr : 0 < s.rho)

include bv bu in
theorem sea_window_borel (κ : ℝ) :
    AEStronglyMeasurable (window s D.links v u κ) ν := by
  let F := fun ω c => if c ≤ s.reference.spacing * κ then
    ‖sea_read_extension s.reference s.mass (D.links ω) c (true,true) (v ω) (u ω)‖ else 0
  have a : ∀ z : Ω → ℝ, Measurable z → Measurable fun ω => F ω (z ω) := by
    intro z hz
    exact Measurable.ite (measurableSet_le hz measurable_const)
      (sea_read_borel s.reference D.links D.measurable s.mass hz
        (measurable_const (a:=(true,true))) bv bu).norm measurable_const
  refine (sea_history_height_sum s.reference D.links D.measurable F a).aestronglyMeasurable.congr ?_
  filter_upwards [stage_admitted s D.law D.links D.measurable] with ω h
  have e : sea_height_set s.reference (D.links ω) = heights (D.links ω) :=
    (sea_history_heights s.reference (D.links ω) h).symm
  simp only [window,e,sum_filter,F,sea_read_active s.reference s.mass (D.links ω) h,
    PositiveHistory.readBin,if_true]

omit [MeasurableSpace Ω] in
theorem sea_inverse_spacing (hr : 0 < s.rho) (P κ : ℝ) :
    (1-s.mass)*(s.reference.spacing*κ) *
      ((Real.sqrt s.reference.spacing * P / s.mass) *
       (Real.sqrt s.reference.spacing * P / s.mass)) =
    (1-s.mass)*κ*(P^2 / s.rho^2) := by
  have a := s.reference.spacing_pos
  rw [← sq,div_pow,mul_pow,Real.sq_sqrt a.le,ActualU1ResidualStage.mass]
  field_simp
  ring

include hv hu hk fv fu hr in
theorem sea_window_pointwise (ω : Ω) (h : gaugeDensity s.reference.beta (D.links ω) ≠ 0) :
    window s D.links v u κ ω ≤ (1-s.mass)*κ*(P^2 / s.rho^2) := by
  have hm := residual_mass_pos s hr
  have ha := s.reference.spacing_pos
  have hq := mul_nonneg ha.le hk
  have hm1 : s.mass ≤ 1 := s.mass_le_one
  rw [← sea_inverse_spacing hr P κ]
  refine (opposite_window _ _ _ h hm hm1 _ _ (hv ω) (hu ω) _ hq).trans ?_
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sub_nonneg.mpr hm1) hq)
  have a := (inverse_cap _ _ _ h hm hm1 (v ω)).trans
    (div_le_div_of_nonneg_right (fv ω h) hm.le)
  have b := (inverse_cap _ _ _ h hm hm1 (u ω)).trans
    (div_le_div_of_nonneg_right (fu ω h) hm.le)
  exact mul_le_mul a b (size_nonneg _) ((size_nonneg _).trans a)

include hv hu hk fv fu hr bv bu in
theorem sea_window_absolute :
    Integrable (window s D.links v u κ) ν ∧
      (∫ ω, window s D.links v u κ ω ∂ν) ≤ (1-s.mass)*κ*(P^2 / s.rho^2) := by
  letI := D.weighted s.mass (residual_mass_pos s hr)
  have e : ∀ᵐ ω ∂ν, window s D.links v u κ ω ≤ (1-s.mass)*κ*(P^2 / s.rho^2) := by
    filter_upwards [stage_admitted s D.law D.links D.measurable] with ω h
    exact sea_window_pointwise D v u hv hu hk fv fu hr ω h
  have i : Integrable (window s D.links v u κ) ν := by
    refine (integrable_const ((1-s.mass)*κ*(P^2 / s.rho^2))).mono' (sea_window_borel D v u bv bu κ) ?_
    filter_upwards [e] with ω h
    rwa [Real.norm_of_nonneg (show 0 ≤ window s D.links v u κ ω from
      sum_nonneg fun _ _ => norm_nonneg _)]
  exact ⟨i,by simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    integral_mono_ae i (integrable_const _) e⟩

#print axioms XuGap.sea_window_borel
#print axioms XuGap.sea_inverse_spacing
#print axioms XuGap.sea_window_pointwise
#print axioms XuGap.sea_window_absolute
end XuGap
