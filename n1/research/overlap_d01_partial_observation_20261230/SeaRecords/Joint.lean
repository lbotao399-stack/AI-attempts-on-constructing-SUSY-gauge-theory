import SeaRecords.Mark

/-! Integrate the atomic measures against the original link law before dividing by the single real normalization. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
open scoped ENNReal
open ProbabilityTheory

def pool (s : ActualU1ResidualStage) (f w : Family s) :=
  (links s).bind (atoms s f w)

def variation (s : ActualU1ResidualStage) (f w : Family s) :=
  ENNReal.ofReal (s.Z.re)⁻¹ • pool s f w

include hs in
theorem pool_mass (hf : Controlled s f A) (hw : Controlled s w B) :
    pool s f w Set.univ = ENNReal.ofReal (∫ U, densityTV s f w U ∂links s) := by
  rw [pool,Measure.bind_apply MeasurableSet.univ (atoms_meas hs hf.meas hw.meas).aemeasurable]
  simp_rw [atoms_mass hs]
  have hp : ∀ U, 0 ≤ densityTV s f w U := fun U => by
    rw [← charge_density hs]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  exact (ofReal_integral_eq_lintegral_ofReal (density_integrable hs hf hw)
    (Filter.Eventually.of_forall hp)).symm

include hs in
theorem law_mass (hf : Controlled s f A) (hw : Controlled s w B) :
    variation s f w Set.univ = ENNReal.ofReal (readTV s f w) := by
  rw [variation,Measure.smul_apply,smul_eq_mul,pool_mass hs hf hw,readTV,div_eq_mul_inv,
    mul_comm _ (s.Z.re)⁻¹, ENNReal.ofReal_mul (inv_nonneg.mpr (stage_positive s hs).le)]

include hs in
theorem finite (hf : Controlled s f A) (hw : Controlled s w B) :
    IsFiniteMeasure (variation s f w) :=
  ⟨by rw [law_mass hs hf hw]; exact ENNReal.ofReal_lt_top⟩

include hs in
theorem pool_integral (hf : Measurable f) (hw : Measurable w)
    {q : Spectator s} (hi : Integrable q (pool s f w)) :
    ∫ p, q p ∂pool s f w = ∫ U, ∫ p, q p ∂atoms s f w U ∂links s := by
  let K : Kernel (Field s) (Field s × ℝ) := ⟨atoms s f w,atoms_meas hs hf hw⟩
  change Integrable q (K ∘ₘ links s) at hi
  rw [Measure.comp_eq_comp_const_apply] at hi
  change ∫ p, q p ∂(K ∘ₘ links s) = _
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hi,Kernel.const_apply]
  rfl

#print axioms XuGap.SeaRecords.pool
#print axioms XuGap.SeaRecords.variation
#print axioms XuGap.SeaRecords.pool_mass
#print axioms XuGap.SeaRecords.law_mass
#print axioms XuGap.SeaRecords.finite
#print axioms XuGap.SeaRecords.pool_integral

end XuGap.SeaRecords
