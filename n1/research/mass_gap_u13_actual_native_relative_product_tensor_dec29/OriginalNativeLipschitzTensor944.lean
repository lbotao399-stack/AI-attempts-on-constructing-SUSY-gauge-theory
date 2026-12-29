import XuGap.OriginalNativeLipschitzFinite944

namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
set_option maxHeartbeats 3000000

theorem originalNativeProductProbability944 {I:Type} [Fintype I] (y:I→ℝ) (hy:∀ i,0≤y i):
    IsProbabilityMeasure (originalNativeProductMeasure944 y):=by
  letI(i:I):IsProbabilityMeasure (originalNativeNoiseMeasure944 (y i)):=
    originalNativeNoiseProbability944 (y i) (hy i)
  unfold originalNativeProductMeasure944
  infer_instance

theorem originalNativeFinSplitIntegral944 {n:ℕ} (y:Fin (n+1)→ℝ) (hy:∀ i,0≤y i)
    (f:(Fin (n+1)→SU2)→ℝ):
    (∫ z:SU2×(Fin n→SU2),f (Fin.cons z.1 z.2) ∂((originalNativeNoiseMeasure944 (y 0)).prod
      (originalNativeProductMeasure944 (fun i:Fin n=>y i.succ))))=
      ∫ v,f v ∂originalNativeProductMeasure944 y:=by
  letI(i:Fin (n+1)):IsProbabilityMeasure (originalNativeNoiseMeasure944 (y i)):=
    originalNativeNoiseProbability944 (y i) (hy i)
  let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>SU2) 0
  have hp:=measurePreserving_piFinSuccAbove (fun i=>originalNativeNoiseMeasure944 (y i)) 0
  have h:= (hp.symm E).integral_comp' f
  simpa [originalNativeProductMeasure944,E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero'] using h

/-- Exact native finite raw product bounded-differences law.
Each coordinate's earlier-held deterministic temperature and
uniform chord Lipschitz constant can differ. No per-step loss other
than true squared sensitivity. -/
theorem originalNativeFiniteLipschitzMgf944 (n:ℕ) (t:ℝ)
    (y L:Fin n→ℝ) (hy:∀ i,2≤y i) (hL:∀ i,0<L i)
    (f:(Fin n→SU2)→ℝ) (hf:Continuous f) (hLip:originalNativeFiniteLip944 L f)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    (∫ u,Real.exp (t*(f u-(∫ v,f v ∂originalNativeProductMeasure944 y)))
      ∂originalNativeProductMeasure944 y)≤
      Real.exp (∑ i,2*originalNearbyConstant944^2*(L i)^2*t^2/(y i)):=by
  induction n with
  | zero=>
    letI:=originalNativeProductProbability944 y (fun i=>Fin.elim0 i)
    let a:(Fin 0→SU2):=fun i=>Fin.elim0 i
    have h(v:Fin 0→SU2):f v=f a:=congrArg f (funext fun i=>Fin.elim0 i)
    simp_rw [h]
    simp
  | succ n ih=>
    let y' : Fin n→ℝ:=fun i=>y i.succ
    let L' : Fin n→ℝ:=fun i=>L i.succ
    let μ:=originalNativeNoiseMeasure944 (y 0)
    let ν:=originalNativeProductMeasure944 y'
    have hy0(i:Fin (n+1)):0≤y i:=by linarith [hy i]
    have hy':∀ i,2≤y' i:=fun i=>hy i.succ
    letI : IsProbabilityMeasure ν:=originalNativeProductProbability944 y' (fun i=>by linarith [hy' i])
    let F:=fun z:SU2×(Fin n→SU2)=>f (Fin.cons z.1 z.2)
    have hF:Continuous F:=hf.comp (originalNativeConsContinuous944 n)
    let G:=originalNativeConditionalAverage944 (y 0) F
    have hG:Continuous G:=originalNativeConditionalAverageContinuous944 (y 0) (hy0 0) F hF
    have hGL:originalNativeFiniteLip944 L' G:=originalNativeAverageFiniteLip944 (y 0) (hy0 0) L hL f hf hLip
    have hh:=ih y' L' hy' (fun i=>hL i.succ) G hG hGL
    have hF0(x:Fin n→SU2)(u v:SU2):(F (u,x)-F (v,x))^2≤L 0^2*originalNativeBondPrice944 (u*v⁻¹):=by
      have he:∀ j:Fin (n+1),j≠0→(Fin.cons u x :Fin (n+1)→SU2) j=(Fin.cons v x :Fin (n+1)→SU2) j:=by
        intro j
        refine Fin.cases ?_ (fun i=>?_) j
        · simp
        · simp
      have h:=hLip 0 (Fin.cons u x) (Fin.cons v x) he
      simpa [F] using h
    have step:=originalNativeLipschitzTensorStep944 ν (y 0) t (L 0)
      (∑ i:Fin n,2*originalNearbyConstant944^2*(L' i)^2*t^2/(y' i)) (hy 0) (hL 0) F hF hF0 hrad
      hh
    have hmean:(∫ z,F z ∂(μ.prod ν))=∫ v,f v ∂originalNativeProductMeasure944 y:=
      originalNativeFinSplitIntegral944 y hy0 f
    rw [hmean] at step
    have hInt:=originalNativeFinSplitIntegral944 y hy0
      (fun u=>Real.exp (t*(f u-(∫ v,f v ∂originalNativeProductMeasure944 y))))
    change (∫ z:SU2×(Fin n→SU2),Real.exp (t*(F z-(∫ v,f v ∂originalNativeProductMeasure944 y))) ∂(μ.prod ν))=_ at hInt
    rw [hInt] at step
    simp only [Fin.sum_univ_succ]
    simpa only [L',y',add_comm] using step

#print axioms originalNativeProductProbability944
#print axioms originalNativeFinSplitIntegral944
#print axioms originalNativeFiniteLipschitzMgf944
end
end XuGap
