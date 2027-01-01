import ActualPortTargetRawPastWord432
import Mathlib.MeasureTheory.Integral.Prod
/-! Physical target past subalgebra is preserved by actual integration
of a whole finite coefficient roster against one fixed latent
probability draw. This does not assert that the fitted birth has
such registered coefficients or that it is multiplicative in words. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 800000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
variable {Ω I:Type*}[MeasurableSpace Ω][Fintype I]

def actualPortIntegratedPastRoster432(ν:Measure Ω)
    (c:TargetNativeGaugeField (N*2)→Ω→I→ℂ)
    (g:I→actualPortGrass432 (Tx N (Fin 3))) (U:TargetNativeGaugeField (N*2)):
    actualPortGrass432 (Tx N (Fin 3)):=
  ∑ i, (∫ z,c U z i ∂ν) • g i

theorem actualPortIntegratedPastRosterMem432(ν:Measure Ω)
    (c:TargetNativeGaugeField (N*2)→Ω→I→ℂ)
    (g:I→actualPortGrass432 (Tx N (Fin 3)))(hg:∀i,g i∈actualPortTargetPastGrass432 N)
    (U:TargetNativeGaugeField (N*2)):
    actualPortIntegratedPastRoster432 ν c g U∈actualPortTargetPastGrass432 N:=by
  exact (actualPortTargetPastGrass432 N).sum_mem fun i _=>
    (actualPortTargetPastGrass432 N).smul_mem (hg i) _

theorem actualPortIntegratedPastRosterLinks432(ν:Measure Ω)
    (c:TargetNativeGaugeField (N*2)→Ω→I→ℂ)
    (g:I→actualPortGrass432 (Tx N (Fin 3)))
    (hc:∀U V:TargetNativeGaugeField (N*2),
      (∀e,actualPortTargetPastLink432 (N:=N) e→U e=V e)→∀z i,c U z i=c V z i)
    (U V:TargetNativeGaugeField (N*2))(hUV:∀e,actualPortTargetPastLink432 (N:=N) e→U e=V e):
    actualPortIntegratedPastRoster432 ν c g U=actualPortIntegratedPastRoster432 ν c g V:=by
  unfold actualPortIntegratedPastRoster432
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z=>hc U V hUV z i

theorem actualPortIntegratedPastRosterTame432(ν:Measure Ω)[IsProbabilityMeasure ν]
    (c:TargetNativeGaugeField (N*2)→Ω→I→ℂ)
    (g:I→actualPortGrass432 (Tx N (Fin 3)))
    (hc:∀i,Measurable (fun p:TargetNativeGaugeField (N*2)×Ω=>c p.1 p.2 i))
    (B:I→ℝ)(hB:∀U z i,‖c U z i‖≤B i)
    (r:actualPortGrass432 (Tx N (Fin 3))→ₗ[ℂ]ℂ):
    Measurable (fun U=>r (actualPortIntegratedPastRoster432 ν c g U)) ∧
      ∀U,‖r (actualPortIntegratedPastRoster432 ν c g U)‖≤∑ i,B i*‖r (g i)‖:=by
  constructor
  · simp only [actualPortIntegratedPastRoster432,map_sum,map_smul,smul_eq_mul]
    exact Finset.measurable_sum _ fun i _=>
      (hc i).stronglyMeasurable.integral_prod_right'.measurable.mul measurable_const
  · intro U
    simp only [actualPortIntegratedPastRoster432,map_sum,map_smul,smul_eq_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [measureReal_def] using (norm_integral_le_of_norm_le_const (μ:=ν)
      (Filter.Eventually.of_forall fun z=>hB U z i))

/-- Integrable latent envelope permits genuinely unbounded Gaussian
draws; the bound on the final finite coefficient is still uniform in U. -/
theorem actualPortIntegratedPastRosterTameEnvelope432(ν:Measure Ω)[IsProbabilityMeasure ν]
    (c:TargetNativeGaugeField (N*2)→Ω→I→ℂ)
    (g:I→actualPortGrass432 (Tx N (Fin 3)))
    (hc:∀i,Measurable (fun p:TargetNativeGaugeField (N*2)×Ω=>c p.1 p.2 i))
    (B:I→Ω→ℝ)(hBi:∀i,Integrable (B i) ν)(hB:∀U z i,‖c U z i‖≤B i z)
    (r:actualPortGrass432 (Tx N (Fin 3))→ₗ[ℂ]ℂ):
    Measurable (fun U=>r (actualPortIntegratedPastRoster432 ν c g U)) ∧
      ∀U,‖r (actualPortIntegratedPastRoster432 ν c g U)‖≤∑ i,(∫ z,B i z ∂ν)*‖r (g i)‖:=by
  constructor
  · simp only [actualPortIntegratedPastRoster432,map_sum,map_smul,smul_eq_mul]
    exact Finset.measurable_sum _ fun i _=>
      (hc i).stronglyMeasurable.integral_prod_right'.measurable.mul measurable_const
  · intro U
    simp only [actualPortIntegratedPastRoster432,map_sum,map_smul,smul_eq_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_integral_le_of_norm_le (hBi i) (Filter.Eventually.of_forall fun z=>hB U z i))
      (norm_nonneg _)

end
end Paper
#print axioms Paper.actualPortIntegratedPastRosterMem432
#print axioms Paper.actualPortIntegratedPastRosterLinks432
#print axioms Paper.actualPortIntegratedPastRosterTame432

#print axioms Paper.actualPortIntegratedPastRosterTameEnvelope432
