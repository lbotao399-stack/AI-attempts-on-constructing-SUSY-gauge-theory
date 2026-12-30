import SeaTranslations.Basis

/-! Translate the link law itself, with the full ordered plaquette product and its original collar. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem relabel_integral (p : Equiv.Perm (Link n))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Config n → E) :
    (∫ U, f (fun j => U (p j)) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n := by
  let e := MeasurableEquiv.arrowCongr' p.symm (MeasurableEquiv.refl SU2)
  have h : MeasurePreserving e (linkMeasure n) (linkMeasure n) :=
    measurePreserving_arrowCongr' (fun _ => gaugeHaar) (fun _ => gaugeHaar)
      p.symm (MeasurableEquiv.refl SU2) (fun _ => MeasurePreserving.id _)
  exact h.integral_comp e.measurableEmbedding f

def step (ν : Fin 4) (U : Config n) : Config n :=
  fun j => U (advance j.1 ν,j.2)

theorem step_integral (ν : Fin 4) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) :
    (∫ U, f (step ν U) ∂linkMeasure n) = ∫ U, f U ∂linkMeasure n :=
  relabel_integral (Equiv.prodCongr (advancePerm ν) (Equiv.refl (Fin 4))) f

theorem step_plaquette (ν : Fin 4) (U : Config n) (x : Site n) (i j : Fin 4) :
    plaquette (step ν U) x i j = plaquette U (advance x ν) i j := by
  simp only [plaquette,step,ActualMicroscopicRowsU01.advance_comm x i ν,ActualMicroscopicRowsU01.advance_comm x j ν]

theorem step_density (ν : Fin 4) (U : Config n) (β : ℝ) :
    gaugeDensity β (step ν U) = gaugeDensity β U := by
  simp only [gaugeDensity,step_plaquette]
  exact Equiv.prod_comp (advancePerm ν) (fun x => ∏ i, ∏ j,
    if i < j then plaquetteWeight β (plaquette U x i j) else 1)

#print axioms XuGap.SeaTranslations.relabel_integral
#print axioms XuGap.SeaTranslations.step
#print axioms XuGap.SeaTranslations.step_integral
#print axioms XuGap.SeaTranslations.step_plaquette
#print axioms XuGap.SeaTranslations.step_density

end XuGap.SeaTranslations
