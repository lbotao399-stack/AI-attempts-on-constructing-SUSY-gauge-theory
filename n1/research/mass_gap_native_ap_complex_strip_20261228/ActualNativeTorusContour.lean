import XuGap.ActualNativeStripContour
import Mathlib.Analysis.Fourier.AddCircleMulti
namespace XuGap.ActualNativeTorusContour
noncomputable section
open scoped Interval
open Set Complex MeasureTheory UnitAddTorus
open XuGap.ActualNativeStripContour
abbrev Torus:=UnitAddTorus (Fin 4)
abbrev Slice:=UnitAddCircle × UnitAddTorus (Fin 3)

def splitCircle (i:Fin 4):Torus≃ᵐ Slice :=
  MeasurableEquiv.piFinSuccAbove (fun _=>UnitAddCircle) i

theorem splitCircle_preserving (i:Fin 4):
    MeasurePreserving (splitCircle i) volume (volume.prod volume) :=
  volume_preserving_piFinSuccAbove (fun _=>UnitAddCircle) i

/-- Actual normalized product Haar Fubini along any one coordinate,
not a generic assertion of independent Fourier coefficients. -/
theorem torus_integral_congr_coordinate (G H:Torus→ℂ) (i:Fin 4)
    (hG:Integrable G) (hH:Integrable H)
    (hs:∀ y:UnitAddTorus (Fin 3),
      (∫ t:UnitAddCircle,G ((splitCircle i).symm (t,y))) =
      (∫ t:UnitAddCircle,H ((splitCircle i).symm (t,y)))) :
    (∫ x:Torus,G x)=∫ x:Torus,H x := by
  let e:=splitCircle i
  have hμ:=MeasurePreserving.symm e (splitCircle_preserving i)
  have hGi : Integrable (G ∘ e.symm) (volume.prod volume):=
    (hμ.integrable_comp_emb e.symm.measurableEmbedding).2 hG
  have hHi : Integrable (H ∘ e.symm) (volume.prod volume):=
    (hμ.integrable_comp_emb e.symm.measurableEmbedding).2 hH
  rw [←hμ.integral_comp' G,←hμ.integral_comp' H]
  change (∫ x:Slice,(G ∘ e.symm) x ∂(volume.prod volume)) = ∫ x:Slice,(H ∘ e.symm) x ∂(volume.prod volume)
  rw [integral_prod_symm _ hGi,integral_prod_symm _ hHi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall hs

/-- One genuine holomorphic contour step applied to a whole
four-torus coefficient; only its selected coordinate is shifted.
Sections use the dimensionless period 1, so the physical momentum
shift is 2π times the imaginary coordinate here. -/
theorem torus_contour_step (G H:C(Torus,ℂ)) (i:Fin 4) (s:ℝ)
    (hsec:∀ y:UnitAddTorus (Fin 3), ∃ f:ℂ→ℂ,
      (∀ z:ℂ,f (z+1)=f z) ∧
      ContinuousOn f ([[0,1]] ×ℂ [[0,s]]) ∧
      DifferentiableOn ℂ f (Ioo (min 0 1) (max 0 1) ×ℂ Ioo (min 0 s) (max 0 s)) ∧
      (∀ t:ℝ,G ((splitCircle i).symm ((t:UnitAddCircle),y))=f (t:ℂ)) ∧
      (∀ t:ℝ,H ((splitCircle i).symm ((t:UnitAddCircle),y))=f ((t:ℂ)+(s:ℂ)*Complex.I))) :
    (∫ x:Torus,G x)=∫ x:Torus,H x := by
  apply torus_integral_congr_coordinate G H i (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (H.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro y
  obtain ⟨f,hp,hc,hd,hG,hH⟩:=hsec y
  rw [←UnitAddCircle.intervalIntegral_preimage 0 (fun t=>G ((splitCircle i).symm (t,y))),
    ←UnitAddCircle.intervalIntegral_preimage 0 (fun t=>H ((splitCircle i).symm (t,y)))]
  simp_rw [zero_add,hG,hH]
  exact periodic_rect_shift f 1 s (by simpa using hp) hc hd

/-- Four successive coordinate contour shifts of the actual
weighted Haar integrand. Its final pointwise exponential bound
therefore pays the true original Fourier coefficient. -/
theorem torus_four_step_bound (f:C(Torus,ℂ)) (n:Fin 4→ℤ)
    (G:Fin 5→C(Torus,ℂ)) (A c:ℝ)
    (h0:∀ x:Torus,G 0 x=mFourier (-n) x • f x)
    (hstep:∀ j:Fin 4,(∫ x:Torus,G j.castSucc x)=∫ x:Torus,G j.succ x)
    (hbound:∀ x:Torus,‖G 4 x‖≤A*Real.exp (-c*∑ i:Fin 4,|(n i:ℝ)|)) :
    ‖mFourierCoeff f n‖≤A*Real.exp (-c*∑ i:Fin 4,|(n i:ℝ)|):=by
  letI : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    norm_num
    infer_instance
  have ha:(∫ x:Torus,G 0 x ∂volume)=mFourierCoeff f n:=by
    unfold mFourierCoeff
    change (∫ x:Torus,G 0 x ∂Measure.pi (fun _:Fin 4=>(volume : Measure UnitAddCircle))) =
      ∫ x:Torus,mFourier (-n) x • f x ∂Measure.pi (fun _:Fin 4=>AddCircle.haarAddCircle)
    have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      norm_num
    rw [hv]
    exact integral_congr_ae (Filter.Eventually.of_forall h0)
  have h01:(∫ x:Torus,G 0 x ∂volume)=∫ x:Torus,G 1 x ∂volume:=hstep (0:Fin 4)
  have h12:(∫ x:Torus,G 1 x ∂volume)=∫ x:Torus,G 2 x ∂volume:=hstep (1:Fin 4)
  have h23:(∫ x:Torus,G 2 x ∂volume)=∫ x:Torus,G 3 x ∂volume:=hstep (2:Fin 4)
  have h34:(∫ x:Torus,G 3 x ∂volume)=∫ x:Torus,G 4 x ∂volume:=hstep (3:Fin 4)
  rw [←ha,h01,h12,h23,h34]
  have h:=norm_integral_le_of_norm_le_const (μ:=(volume:Measure Torus))
    (Filter.Eventually.of_forall hbound)
  simpa using h

#print axioms XuGap.ActualNativeTorusContour.splitCircle_preserving
#print axioms XuGap.ActualNativeTorusContour.torus_integral_congr_coordinate
#print axioms XuGap.ActualNativeTorusContour.torus_contour_step
#print axioms XuGap.ActualNativeTorusContour.torus_four_step_bound
end
end XuGap.ActualNativeTorusContour
