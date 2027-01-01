import ActualOldOrdinaryPhysicalCarryPhase432
import ActualOldScalarCoverRebind432
/-! Exact true physical Fourier carry shift and subtraction, for
two explicit real momentum symbols and their own integrable reads.
This isolates the Bochner integral elaboration from the alias roster. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 2000000

theorem actualOldOrdinaryPhysicalCarryIntegral432(f g:Momentum→ℂ)(d:LiftVector)(μ:Fin 4)(w:ℤ)
    (hf:IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p (d-Pi.single μ w):ℂ))*f p)
      physicalMomentumBox)
    (hg:IntegrableOn (fun p:Momentum=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*g p)
      physicalMomentumBox):
    actualPhysicalScalarComplexCoeff432 f (d-Pi.single μ w)-actualPhysicalScalarComplexCoeff432 g d=
      actualPhysicalScalarComplexCoeff432
        (fun p=>Complex.exp (Complex.I*(p μ:ℂ)*(w:ℂ))*f p-g p) d:=by
  let a:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p (d-Pi.single μ w):ℂ))*f p
  let b:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*g p
  let c:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p d:ℂ))*
    (Complex.exp (Complex.I*(p μ:ℂ)*(w:ℂ))*f p-g p)
  have he:∀p:Momentum,a p-b p=c p:=by
    intro p
    dsimp only [a,b,c]
    rw [actualOldOrdinaryPhysicalCarryPhase432 p d μ w]
    ring
  have hfi:Integrable a (volume.restrict physicalMomentumBox):=hf
  have hgi:Integrable b (volume.restrict physicalMomentumBox):=hg
  have hint: (∫p in physicalMomentumBox,a p)-(∫p in physicalMomentumBox,b p)=
      ∫p in physicalMomentumBox,c p:=by
    rw [←integral_sub hfi hgi]
    exact integral_congr_ae (Filter.Eventually.of_forall he)
  unfold actualPhysicalScalarComplexCoeff432
  change ((1/(2*Real.pi)^4:ℝ):ℂ)*(∫p in physicalMomentumBox,a p)-
    ((1/(2*Real.pi)^4:ℝ):ℂ)*(∫p in physicalMomentumBox,b p)=
    ((1/(2*Real.pi)^4:ℝ):ℂ)*(∫p in physicalMomentumBox,c p)
  rw [←mul_sub,hint]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPhysicalCarryIntegral432
