import ActualOrdinaryEllFourierContourCap432
import Mathlib.MeasureTheory.Integral.TorusIntegral

noncomputable section
namespace Step17Source.Occupied.Marked
open Set MeasureTheory
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Interval Topology

/-- Actual remaining three physical real momentum coordinates
after removing one physical axis. -/
def actualFourierRestBox432 :Set (Fin 3→ℝ):=
  Set.Icc (fun _=>-Real.pi) (fun _=>Real.pi)

/-- Literal one-coordinate Fubini decomposition of the actual
physical Fourier cube, integrating the selected axis INSIDE
the remaining three. Uses the true volume-preserving insertNth
equivalence, no independent Fourier normalization. -/
theorem actualPhysicalFourierBoxFubini432
    (F:(Fin 4→ℝ)→ℂ)(hF:IntegrableOn F physicalMomentumBox)
    (i:Fin 4):
    (∫ p in physicalMomentumBox,F p)=
      ∫ y in actualFourierRestBox432,
        ∫ x in Set.Icc (-Real.pi) Real.pi,F (i.insertNth x y):=by
  let e : ℝ×(Fin 3→ℝ)≃ᵐ (Fin 4→ℝ):=
    (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i).symm
  have hem:MeasurePreserving e:=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4=>ℝ) i).symm _
  have he:e ⁻¹' physicalMomentumBox=
      Set.Icc (-Real.pi) Real.pi ×ˢ actualFourierRestBox432:=by
    rw [actualOrdinaryEllBoxEq432]
    exact ((Fin.insertNthOrderIso (fun _=>ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hp:IntegrableOn (F∘e)
      (Set.Icc (-Real.pi) Real.pi ×ˢ actualFourierRestBox432)
      ((volume:Measure ℝ).prod (volume:Measure (Fin 3→ℝ))) :=by
    rw [←Measure.volume_eq_prod,←he,hem.integrableOn_comp_preimage e.measurableEmbedding]
    exact hF
  calc
    _=∫ p in Set.Icc (-Real.pi) Real.pi ×ˢ actualFourierRestBox432,
        F (e p) ∂(volume:Measure ℝ).prod (volume:Measure (Fin 3→ℝ)):=by
      rw [←hem.map_eq,setIntegral_map_equiv,he,Measure.volume_eq_prod]
    _=∫ p in actualFourierRestBox432 ×ˢ Set.Icc (-Real.pi) Real.pi,
        F (e p.swap) ∂(volume:Measure (Fin 3→ℝ)).prod (volume:Measure ℝ):=
      (setIntegral_prod_swap (Set.Icc (-Real.pi) Real.pi) actualFourierRestBox432
        (fun p=>F (e p))).symm
    _=∫ y in actualFourierRestBox432,
        ∫ x in Set.Icc (-Real.pi) Real.pi,F (e (x,y)):=by
      exact setIntegral_prod _ hp.swap
    _=_:=by
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- If the exact one-axis interval Fourier contour shift holds
at every remaining physical real coordinate, the actual
four-dimensional box integral shifts in that axis. -/
theorem actualPhysicalFourierBoxSliceShift432
    (F G:(Fin 4→ℝ)→ℂ)
    (hF:IntegrableOn F physicalMomentumBox)
    (hG:IntegrableOn G physicalMomentumBox)(i:Fin 4)
    (hs:∀y∈actualFourierRestBox432,
      (∫ x:ℝ in -Real.pi..Real.pi,F (i.insertNth x y))=
        ∫ x:ℝ in -Real.pi..Real.pi,G (i.insertNth x y)):
    (∫ p in physicalMomentumBox,F p)=∫ p in physicalMomentumBox,G p:=by
  rw [actualPhysicalFourierBoxFubini432 F hF i,
    actualPhysicalFourierBoxFubini432 G hG i]
  apply setIntegral_congr_fun (by unfold actualFourierRestBox432; exact measurableSet_Icc)
  intro y hy
  have hpi: -Real.pi≤Real.pi:=by linarith [Real.pi_pos]
  have h:=hs y hy
  simp_rw [intervalIntegral.integral_of_le hpi,
    Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPhysicalFourierBoxFubini432
#print axioms Step17Source.Occupied.Marked.actualPhysicalFourierBoxSliceShift432
