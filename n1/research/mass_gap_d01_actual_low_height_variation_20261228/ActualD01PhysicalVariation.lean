import XuGap.ActualD01PhysicalHeightDensity
import Mathlib.Data.Real.Sqrt
set_option linter.unusedSectionVars false
namespace XuGap.ActualD01PhysicalVariation
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualD01SpectralProjection ActualD01PhysicalRowNorm ActualD01PhysicalHeightDensity
open ActualU2VacuumLaw
variable (r:ActualU1FiniteRegulator)
def actualHeightSet (U:r.gaugeConfig) (q:ℝ):Finset ℝ:=
  (Finset.univ.image (fun i:Slot r.geometry.n=>Real.sqrt (energyEigen U i))).filter (fun c=>0<c ∧ c≤q)
def actualHeightBudget (U:r.gaugeConfig) (C:Finset ℝ) (f:r.slots → ℂ):ℝ:=
  ∑ c∈C,(physicalInverseRowNorm U c f)^2
theorem actual_height_budget_nonnegative (U:r.gaugeConfig) (C:Finset ℝ) (f:r.slots → ℂ):
    0≤actualHeightBudget r U C f:=Finset.sum_nonneg fun _ _=>sq_nonneg _
theorem actual_height_variation_bound (U:r.gaugeConfig) (C:Finset ℝ) (q:ℝ) (hq:0≤q) (hq1:q≤1)
    (hs:∀ c∈C,0≤c∧c≤q)
    (f g:r.gaugeConfig → r.slots → ℂ)
    (hf:∀ U,f U ᵥ* chir=f U) (hg:∀ U,g U ᵥ* chir= -g U):
    (∑ c∈C,‖heightDensity r c f g U‖)≤
      originalVacuumDensity r U*q*
        Real.sqrt (actualHeightBudget r U C (f U))*Real.sqrt (actualHeightBudget r U C (g U)) := by
  have hρ:=originalVacuumDensity_nonneg r U
  calc
    _≤∑ c∈C, originalVacuumDensity r U*c*physicalInverseRowNorm U c (f U)*physicalInverseRowNorm U c (g U):=
      Finset.sum_le_sum fun c hc=>actual_height_density_bound r c (hs c hc).1 ((hs c hc).2.trans hq1) f g hf hg U
    _≤∑ c∈C, originalVacuumDensity r U*q*physicalInverseRowNorm U c (f U)*physicalInverseRowNorm U c (g U):=by
      apply Finset.sum_le_sum
      intro c hc
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs c hc).2 hρ) (norm_nonneg _)) (norm_nonneg _)
    _=(originalVacuumDensity r U*q)*(∑ c∈C,physicalInverseRowNorm U c (f U)*physicalInverseRowNorm U c (g U)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      ring
    _≤(originalVacuumDensity r U*q)*(Real.sqrt (actualHeightBudget r U C (f U))*Real.sqrt (actualHeightBudget r U C (g U))):=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt C _ _) (mul_nonneg hρ hq)
    _=_:=by ring
theorem actual_low_height_variation (U:r.gaugeConfig) (q:ℝ) (hq:0≤q) (hq1:q≤1)
    (f g:r.gaugeConfig → r.slots → ℂ)
    (hf:∀ U,f U ᵥ* chir=f U) (hg:∀ U,g U ᵥ* chir= -g U):
    (∑ c∈actualHeightSet r U q,‖heightDensity r c f g U‖)≤
      originalVacuumDensity r U*q*
        Real.sqrt (actualHeightBudget r U (actualHeightSet r U q) (f U))*
        Real.sqrt (actualHeightBudget r U (actualHeightSet r U q) (g U)) := by
  apply actual_height_variation_bound r U _ q hq hq1
  · intro c hc
    have hh:0<c∧c≤q:=(Finset.mem_filter.mp hc).2
    exact ⟨hh.1.le,hh.2⟩
  · exact hf
  · exact hg
#print axioms actual_height_budget_nonnegative
#print axioms actual_height_variation_bound
#print axioms actual_low_height_variation
end
end XuGap.ActualD01PhysicalVariation
