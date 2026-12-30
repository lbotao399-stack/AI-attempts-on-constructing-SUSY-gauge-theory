import SelectedSector.AxisModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The scaled sine converges to the exact energy difference.
At zero difference the sine vanishes at every mesh, so the closed
window retains all atoms at the upper endpoint. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

def scaledSine (n : ℕ) (x : ℝ) : ℝ :=
  ((n:ℝ)+1) * Real.sin (1/((n:ℝ)+1) * x)

theorem sine_energy (x : ℝ) : Tendsto (fun n => scaledSine n x) atTop (𝓝 x) := by
  have h : HasDerivAt (fun t : ℝ => Real.sin (t*x)) x 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const x).sin
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < 1/((n:ℝ)+1) by positivity⟩
  simpa only [Function.comp_def,zero_add,zero_mul,Real.sin_zero,sub_zero,
    one_div,inv_inv,smul_eq_mul,scaledSine] using h.tendsto_slope_zero_right.comp ht

theorem closed_window (x : ℝ) :
    Tendsto (fun n => ramp n (scaledSine n x)) atTop (𝓝 (if x ≤ 0 then 1 else 0)) := by
  by_cases hx : x ≤ 0
  · rw [if_pos hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [sine_sign x] with n hn
    have he : scaledSine n x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (hn.mpr hx)
    simp [ramp,max_eq_right he]
  rw [if_neg hx]
  have hp := lt_of_not_ge hx
  apply tendsto_const_nhds.congr'
  filter_upwards [(sine_energy x).eventually (lt_mem_nhds (half_lt_self hp)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(x/2)))] with n he hn
  have h1 := (div_le_iff₀ (half_pos hp)).mp hn
  have h2 := mul_le_mul_of_nonneg_left (he.le.trans (le_max_left _ 0)) (Nat.cast_nonneg n)
  exact (max_eq_left (sub_nonpos.mpr (h1.trans h2))).symm

def scalarDamping (m : ℕ) (x : ℝ) := ((1 + max x 0)^m)⁻¹

theorem scalarDamping.continuous (m : ℕ) : Continuous (scalarDamping m) :=
  Continuous.inv₀ (f:=fun x : ℝ => (1 + max x 0)^m) (by fun_prop) (by intro x; positivity)

theorem scalarDamping.mem (m : ℕ) (x : ℝ) : scalarDamping m x ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold scalarDamping; positivity,
   inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (le_max_right _ _)))⟩

#print axioms XuGap.SelectedSector.scaledSine
#print axioms XuGap.SelectedSector.sine_energy
#print axioms XuGap.SelectedSector.closed_window
#print axioms XuGap.SelectedSector.scalarDamping
#print axioms XuGap.SelectedSector.scalarDamping.continuous
#print axioms XuGap.SelectedSector.scalarDamping.mem
end XuGap.SelectedSector
