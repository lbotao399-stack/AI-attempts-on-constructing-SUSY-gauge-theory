import ActualOldOrdinaryPhysicalCarryIntegral432
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
/-! Original continuous momentum coefficient ignores a single
exceptional point p=0. This does not infer any equality of the
literal totalized Gram inverse at p=0 or on a finite discrete
frequency grid. Same actual physical momentum box/phase and
normalizing (2π)^-4. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set MeasureTheory Complex
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryPhysicalCoefficientPuncture432(f g:Momentum→ℂ)(d:LiftVector)
    (h:∀p∈physicalMomentumBox,p≠0→f p=g p):
    actualPhysicalScalarComplexCoeff432 f d=actualPhysicalScalarComplexCoeff432 g d:=by
  have hbox:MeasurableSet physicalMomentumBox:=by
    unfold physicalMomentumBox
    rw [show {p:Momentum | ∀i:Fin 4,-Real.pi≤p i ∧ p i≤Real.pi}=
      (⋂i:Fin 4,(fun p:Momentum=>p i) ⁻¹' Icc (-Real.pi) Real.pi) by ext p;simp]
    exact MeasurableSet.iInter (fun i=> (measurable_pi_apply i) measurableSet_Icc)
  have hne:∀ᵐ p ∂volume.restrict physicalMomentumBox,(p:Momentum)≠0:=
    (volume.restrict physicalMomentumBox).ae_ne 0
  have he:∀ᵐ p ∂volume.restrict physicalMomentumBox,
      Complex.exp (-Complex.I*(dotLift p d:ℂ))*f p=
      Complex.exp (-Complex.I*(dotLift p d:ℂ))*g p:=by
    filter_upwards [ae_restrict_mem hbox,hne] with p hp h0
    rw [h p hp h0]
  unfold actualPhysicalScalarComplexCoeff432
  rw [integral_congr_ae he]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPhysicalCoefficientPuncture432
