import ActualOldScalarCoverRebind432
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! True physical centered momentum cube and original signed cover
Fourier coefficient. Reflection p→−p preserves actual cube Haar
volume and changes d→−d. Particle transpose-reflection therefore
reuses the same physical fine-cell phase convention on reflected
lift, never complex conjugation at a complex strip momentum. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Set Complex MeasureTheory
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryMomentumBoxNeg432:
    (fun p:Momentum=>-p) ⁻¹' physicalMomentumBox=physicalMomentumBox:=by
  ext p
  change (∀i:Fin 4,-Real.pi≤-p i ∧ -p i≤Real.pi)↔∀i:Fin 4,-Real.pi≤p i ∧ p i≤Real.pi
  constructor <;> intro h i <;> obtain ⟨h1,h2⟩:=h i <;> constructor <;> linarith

theorem actualOldOrdinaryMomentumBoxNegMeasure432:
    MeasurePreserving (fun p:Momentum=>-p) (volume.restrict physicalMomentumBox)
      (volume.restrict physicalMomentumBox):=by
  have hmp:MeasurePreserving (fun p:Momentum=>-p) volume volume:=volume_preserving_pi (fun (_:Fin 4)=>Measure.measurePreserving_neg (volume:Measure ℝ))
  refine ⟨hmp.measurable,?_⟩
  ext t ht
  rw [Measure.map_apply hmp.measurable ht,Measure.restrict_apply (hmp.measurable ht),Measure.restrict_apply ht]
  have hs:(fun p:Momentum=>-p) ⁻¹' (t∩physicalMomentumBox)=
      (fun p:Momentum=>-p) ⁻¹' t∩physicalMomentumBox:=by
    rw [Set.preimage_inter,actualOldOrdinaryMomentumBoxNeg432]
  have hbox:MeasurableSet physicalMomentumBox:=by
    unfold physicalMomentumBox
    rw [show {p:Momentum | ∀i:Fin 4,-Real.pi≤p i ∧ p i≤Real.pi}=
      (⋂i:Fin 4,(fun p:Momentum=>p i) ⁻¹' Icc (-Real.pi) Real.pi) by ext p;simp]
    exact MeasurableSet.iInter (fun i=> (measurable_pi_apply i) measurableSet_Icc)
  rw [←hs,←Measure.map_apply hmp.measurable (ht.inter hbox),hmp.map_eq]

theorem actualOldOrdinaryPhysicalReflectedFourier432(f:Momentum→ℂ)(d:LiftVector):
    actualPhysicalScalarComplexCoeff432 (fun p=>f (-p)) d=
      actualPhysicalScalarComplexCoeff432 f (-d):=by
  let g:Momentum→ℂ:=fun p=>Complex.exp (-Complex.I*(dotLift p (-d):ℂ))*f p
  have hi:=actualOldOrdinaryMomentumBoxNegMeasure432.integral_comp
    (MeasurableEquiv.neg Momentum).measurableEmbedding g
  have he:∀p:Momentum,g (-p)=Complex.exp (-Complex.I*(dotLift p d:ℂ))*f (-p):=by
    intro p
    have h:dotLift (-p) (-d)=dotLift p d:=by
      unfold dotLift
      simp only [Pi.neg_apply,Int.cast_neg,neg_mul_neg]
    simp [g,h]
  simp_rw [he] at hi
  unfold actualPhysicalScalarComplexCoeff432
  exact congrArg (fun z:ℂ=>((1/(2*Real.pi)^4:ℝ):ℂ)*z) hi
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryMomentumBoxNeg432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryMomentumBoxNegMeasure432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPhysicalReflectedFourier432
