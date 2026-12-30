import XuGap.WardMassOrderAdjusted
import XuGap.WardDefectBottom
import XuGap.WardDefectIntegrate

/-!
# The literal index gives a floor on the quadratic loss
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem charge_drag (U : r.gaugeConfig) (hu : gaugeDensity r.beta U ≠ 0)
    (hv : 0 < v) (h : ℝ) :
    |chargeValue r U| * h^2 / 32 ≤ drag (tilt (origin U) v h) := by
  classical
  let S := Finset.univ.filter fun i => WardGram.singular (WardGram.kernel U 0) i = 0
  have hL : |chargeValue r U| ≤ (S.card : ℝ) := by
    have hI : (indexValue r U).natAbs ≤ S.card := index_bottom r U 0 hu le_rfl
    rw [charge_agrees r U hu,← Int.cast_abs, ← Int.cast_natAbs]
    exact_mod_cast hI
  have h0 : ∀ i ∈ S, origin U i = 0 := by
    intro i hi
    have he := (Finset.mem_filter.mp hi).2
    rw [origin,← WardGram.singular_sq,he,zero_pow (by decide : 2 ≠ 0)]
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hL (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 32)).trans
    (bottom_le _ hv h S h0)

def attenuation (h x : ℝ) := Real.exp (-(|x| * h^2 / 32))

theorem attenuation_cont (h : ℝ) : Continuous (attenuation h) :=
  ((((continuous_id.abs.mul continuous_const).div_const _)).neg).rexp

theorem under_index (U : r.gaugeConfig) (hs : small v h) :
    adjusted r.beta v h U ≤ weight r.beta v U * attenuation h (chargeValue r U) := by
  by_cases hu : gaugeDensity r.beta U = 0
  · simp [adjusted,weight,density,hu]
  refine (adjusted_le _ _ r.geometry.even hs).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (charge_drag r U hu hs.1 h)))
    (weight_nn _ _ r.geometry.even hs.1)

#print axioms XuGap.WardMassOrder.charge_drag
#print axioms XuGap.WardMassOrder.attenuation
#print axioms XuGap.WardMassOrder.attenuation_cont
#print axioms XuGap.WardMassOrder.under_index

end XuGap.WardMassOrder
