import XuGap.WardImbalanceOriginal

/-!
# A deterministic increment that works on every admitted field
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def dimension := (Fintype.card r.slots:ℝ)

theorem dimension_pos : 0 < dimension r := by unfold dimension; positivity

theorem within (U : r.gaugeConfig) (hu : gaugeDensity r.beta U ≠ 0) :
    |(indexValue r U:ℝ)| ≤ dimension r := by
  have h : modeCount r U ≤ Fintype.card r.slots := by
    simpa only [Module.finrank_fintype_fun_eq_card] using
      (LinearMap.ker (r.actualD U).mulVecLin).finrank_le
  have he : |indexValue r U| ≤ (Fintype.card r.slots:ℤ) :=
    (index_bound r U hu).trans (by exact_mod_cast h)
  unfold dimension
  exact_mod_cast he

def step := (dimension r)⁻¹

theorem step_pos : 0 < step r := inv_pos.mpr (dimension_pos r)

theorem step_bound (U : r.gaugeConfig) (hu : gaugeDensity r.beta U ≠ 0) :
    |step r * (indexValue r U:ℝ) / 2| ≤ 1/2 := by
  rw [abs_div,abs_mul,abs_of_pos (step_pos r),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hw := mul_le_mul_of_nonneg_left (within r U hu) (step_pos r).le
  rw [step,inv_mul_cancel₀ (dimension_pos r).ne'] at hw
  exact div_le_div_of_nonneg_right hw (by norm_num)

#print axioms XuGap.WardImbalance.dimension
#print axioms XuGap.WardImbalance.dimension_pos
#print axioms XuGap.WardImbalance.within
#print axioms XuGap.WardImbalance.step
#print axioms XuGap.WardImbalance.step_pos
#print axioms XuGap.WardImbalance.step_bound

end XuGap.WardImbalance
