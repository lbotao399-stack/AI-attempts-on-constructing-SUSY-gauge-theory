import XuGap.ActualD01HeightBudgetIdentity
namespace XuGap.ActualD01IntegratedVariation
noncomputable section
open scoped Matrix BigOperators
open MeasureTheory ActualFiniteSU2OverlapU01 ActualD01SpectralProjection ActualD01PhysicalRowNorm
open ActualD01PhysicalHeightDensity ActualD01PhysicalVariation ActualD01HeightBudgetIdentity ActualU2VacuumLaw
variable (r:ActualU1FiniteRegulator)
def rawLowVariation (q:ℝ) (f g:r.gaugeConfig → r.slots → ℂ) (U:r.gaugeConfig):ℝ:=
  ∑ c∈actualHeightSet r U q,‖heightDensity r c f g U‖
def weightedInverseBudget (q:ℝ) (f:r.gaugeConfig → r.slots → ℂ) (U:r.gaugeConfig):ℝ:=
  originalVacuumDensity r U*‖rowEuc (f U ᵥ* ((overlap U)⁻¹*lowProjection U q))‖^2
theorem rawLowVariation_nonneg (q:ℝ) (f g:r.gaugeConfig → r.slots → ℂ) (U:r.gaugeConfig):
    0≤rawLowVariation r q f g U:=Finset.sum_nonneg fun _ _=>norm_nonneg _
theorem weightedInverseBudget_nonneg (q:ℝ) (f:r.gaugeConfig → r.slots → ℂ) (U:r.gaugeConfig):
    0≤weightedInverseBudget r q f U:=mul_nonneg (originalVacuumDensity_nonneg r U) (sq_nonneg _)
theorem raw_low_young_bound (q:ℝ) (hq:0≤q) (hq1:q≤1)
    (f g:r.gaugeConfig → r.slots → ℂ)
    (hf:∀ U,f U ᵥ* chir=f U) (hg:∀ U,g U ᵥ* chir= -g U) (U:r.gaugeConfig):
    rawLowVariation r q f g U≤q/2*(weightedInverseBudget r q f U+weightedInverseBudget r q g U) := by
  have h:=actual_low_height_variation r U q hq hq1 f g hf hg
  rw [height_budget_low_identity r U q hq (f U),height_budget_low_identity r U q hq (g U),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at h
  apply le_trans h
  let x:=‖rowEuc (f U ᵥ* ((overlap U)⁻¹*lowProjection U q))‖
  let y:=‖rowEuc (g U ᵥ* ((overlap U)⁻¹*lowProjection U q))‖
  let ρ:=originalVacuumDensity r U
  have hxy:x*y≤(x^2+y^2)/2:=by nlinarith [sq_nonneg (x-y)]
  have hmul:=mul_le_mul_of_nonneg_left hxy (mul_nonneg (originalVacuumDensity_nonneg r U) hq)
  change ρ*q*x*y≤q/2*(ρ*x^2+ρ*y^2)
  nlinarith only [hmul]
theorem actual_integrated_low_variation (q:ℝ) (hq:0≤q) (hq1:q≤1)
    (f g:r.gaugeConfig → r.slots → ℂ)
    (hf:∀ U,f U ᵥ* chir=f U) (hg:∀ U,g U ᵥ* chir= -g U)
    (hF:Integrable (weightedInverseBudget r q f) (linkMeasure r.geometry.n))
    (hG:Integrable (weightedInverseBudget r q g) (linkMeasure r.geometry.n))
    (hV:AEStronglyMeasurable (rawLowVariation r q f g) (linkMeasure r.geometry.n)):
    (∫ U,rawLowVariation r q f g U ∂linkMeasure r.geometry.n)≤
      q/2*((∫ U,weightedInverseBudget r q f U ∂linkMeasure r.geometry.n)+
        (∫ U,weightedInverseBudget r q g U ∂linkMeasure r.geometry.n)) := by
  let w:=fun U=>q/2*(weightedInverseBudget r q f U+weightedInverseBudget r q g U)
  have hw:Integrable w (linkMeasure r.geometry.n):=(hF.add hG).const_mul _
  have hle:∀ U,rawLowVariation r q f g U≤w U:=raw_low_young_bound r q hq hq1 f g hf hg
  have hVi:Integrable (rawLowVariation r q f g) (linkMeasure r.geometry.n):=by
    apply hw.mono' hV
    filter_upwards [] with U
    rw [Real.norm_of_nonneg (rawLowVariation_nonneg r q f g U)]
    exact hle U
  calc
    _≤∫ U,w U ∂linkMeasure r.geometry.n:=integral_mono hVi hw hle
    _=_:=by dsimp [w]; rw [integral_const_mul,integral_add hF hG]
#print axioms rawLowVariation_nonneg
#print axioms weightedInverseBudget_nonneg
#print axioms raw_low_young_bound
#print axioms actual_integrated_low_variation
end
end XuGap.ActualD01IntegratedVariation
