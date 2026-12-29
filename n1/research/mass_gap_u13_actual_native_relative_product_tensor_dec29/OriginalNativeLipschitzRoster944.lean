import XuGap.OriginalNativeLipschitzTensor944

namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
set_option maxHeartbeats 2000000

/-- Exact arbitrary physical finite roster, reindexed by a bijection,
not selected or fitted by the tested observable. -/
theorem originalNativeRosterLipschitzMgf944 {I:Type} [Fintype I] (t:ℝ)
    (y L:I→ℝ) (hy:∀ i,2≤y i) (hL:∀ i,0<L i)
    (f:(I→SU2)→ℝ) (hf:Continuous f)
    (hLip:∀ i u v,(∀ j,j≠i→u j=v j)→
      (f u-f v)^2≤(L i)^2*originalNativeBondPrice944 (u i*(v i)⁻¹))
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    (∫ u,Real.exp (t*(f u-(∫ v,f v ∂originalNativeProductMeasure944 y)))
      ∂originalNativeProductMeasure944 y)≤
      Real.exp (∑ i,2*originalNearbyConstant944^2*(L i)^2*t^2/(y i)):=by
  let e:Fin (Fintype.card I)≃I:=(Fintype.equivFin I).symm
  let E:=MeasurableEquiv.piCongrLeft (fun _:I=>SU2) e
  let y':Fin (Fintype.card I)→ℝ:=y∘e
  let L':Fin (Fintype.card I)→ℝ:=L∘e
  let F:=f∘E
  letI(i:I):IsProbabilityMeasure (originalNativeNoiseMeasure944 (y i)):=
    originalNativeNoiseProbability944 (y i) (by linarith [hy i])
  have he:∀ (v:Fin (Fintype.card I)→SU2) i,E v i=v (e.symm i):=by
    intro v i
    have hh:=MeasurableEquiv.piCongrLeft_apply_apply e (β:=fun _:I=>SU2) v (e.symm i)
    change E v (e (e.symm i))=v (e.symm i) at hh
    simpa using hh
  have hEc:Continuous E:=by
    apply continuous_pi
    intro i
    simp_rw [he]
    exact continuous_apply _
  have hF:Continuous F:=hf.comp hEc
  have hFL:originalNativeFiniteLip944 L' F:=by
    intro i u v huv
    have h:=hLip (e i) (E u) (E v) (fun j hj=>by
      rw [he,he]
      exact huv _ (fun h=>hj (by rw [←h,e.apply_symm_apply])))
    change (f (E u)-f (E v))^2≤(L (e i))^2*originalNativeBondPrice944 (u i*(v i)⁻¹)
    simpa only [he,e.symm_apply_apply] using h
  have hp:MeasurePreserving E (originalNativeProductMeasure944 y') (originalNativeProductMeasure944 y):=
    measurePreserving_piCongrLeft (fun i=>originalNativeNoiseMeasure944 (y i)) e
  have hmean:(∫ v,F v ∂originalNativeProductMeasure944 y')=∫ v,f v ∂originalNativeProductMeasure944 y:=
    hp.integral_comp' f
  have h:=originalNativeFiniteLipschitzMgf944 (Fintype.card I) t y' L'
    (fun i=>hy (e i)) (fun i=>hL (e i)) F hF hFL hrad
  rw [hmean] at h
  have heq:=hp.integral_comp' (fun u=>Real.exp (t*(f u-(∫ v,f v ∂originalNativeProductMeasure944 y))))
  change (∫ u,Real.exp (t*(F u-(∫ v,f v ∂originalNativeProductMeasure944 y))) ∂originalNativeProductMeasure944 y')=_ at heq
  rw [heq] at h
  have hs:(∑ i:Fin (Fintype.card I),2*originalNearbyConstant944^2*(L' i)^2*t^2/(y' i))=
      ∑ i:I,2*originalNearbyConstant944^2*(L i)^2*t^2/(y i):=by
    exact Fintype.sum_equiv e _ _ (fun _=>rfl)
  rwa [hs] at h

#print axioms originalNativeRosterLipschitzMgf944
end
end XuGap
