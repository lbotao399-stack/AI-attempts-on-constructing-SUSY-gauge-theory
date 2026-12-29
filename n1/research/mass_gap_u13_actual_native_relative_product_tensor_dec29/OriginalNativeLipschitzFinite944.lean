import XuGap.OriginalNativeLipschitzTensorStep944
import XuGap.OriginalNativeNoiseProduct944
import Mathlib.MeasureTheory.Constructions.Pi

namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
set_option maxHeartbeats 2500000

def originalNativeFiniteLip944 {n:ℕ} (L:Fin n→ℝ) (f:(Fin n→SU2)→ℝ):Prop:=
  ∀ i u v,(∀ j,j≠i→u j=v j)→(f u-f v)^2≤(L i)^2*originalNativeBondPrice944 (u i*(v i)⁻¹)

theorem originalNativeConsContinuous944 (n:ℕ):
    Continuous (fun z:SU2×(Fin n→SU2)=>(Fin.cons z.1 z.2 : Fin (n + 1)→SU2)):=by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · simpa using continuous_fst (X:=SU2) (Y:=Fin n→SU2)
  · simpa using (continuous_apply j).comp (continuous_snd (X:=SU2) (Y:=Fin n→SU2))

theorem originalNativeAverageFiniteLip944 {n:ℕ} (y:ℝ) (hy:0≤y)
    (L:Fin (n+1)→ℝ) (hL:∀ i,0<L i)
    (f:(Fin (n+1)→SU2)→ℝ) (hf:Continuous f) (hLip:originalNativeFiniteLip944 L f):
    originalNativeFiniteLip944 (fun i=>L i.succ)
      (originalNativeConditionalAverage944 y (fun z:SU2×(Fin n→SU2)=>f (Fin.cons z.1 z.2))):=by
  intro i u v huv
  let D:=L i.succ*Real.sqrt (originalNativeBondPrice944 (u i*(v i)⁻¹))
  have hp:0≤originalNativeBondPrice944 (u i*(v i)⁻¹):=originalNativeBondPriceNonnegative944 _
  have hD:0≤D:=mul_nonneg (hL _).le (Real.sqrt_nonneg _)
  have hD2:D^2=(L i.succ)^2*originalNativeBondPrice944 (u i*(v i)⁻¹):=by
    unfold D
    rw [mul_pow,Real.sq_sqrt hp]
  have hpt(w:SU2):|f (Fin.cons w u)-f (Fin.cons w v)|≤D:=by
    have hEq:∀ j:Fin (n+1),j≠i.succ→(Fin.cons w u : Fin (n+1)→SU2) j=(Fin.cons w v : Fin (n+1)→SU2) j:=by
      intro j
      refine Fin.cases ?_ (fun k=>?_) j
      · simp
      · intro hk
        simp only [Fin.cons_succ]
        exact huv k (fun he=>hk (congrArg Fin.succ he))
    have h:=hLip i.succ (Fin.cons w u) (Fin.cons w v) hEq
    simp only [Fin.cons_succ] at h
    rw [←hD2] at h
    nlinarith [sq_abs (f (Fin.cons w u)-f (Fin.cons w v)),abs_nonneg (f (Fin.cons w u)-f (Fin.cons w v))]
  have he:=originalNativeConditionalAverageLipschitz944 y hy
    (fun z:SU2×(Fin n→SU2)=>f (Fin.cons z.1 z.2))
      (hf.comp (originalNativeConsContinuous944 n)) u v D hpt
  rw [←hD2]
  exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) he 2)

theorem originalNativeFinProductSplit944 {n:ℕ} (y:Fin (n+1)→ℝ) (hy:∀ i,0≤y i):
    MeasurePreserving (fun z:SU2×(Fin n→SU2)=>Fin.cons z.1 z.2)
      ((originalNativeNoiseMeasure944 (y 0)).prod
        (originalNativeProductMeasure944 (fun i:Fin n=>y i.succ)))
      (originalNativeProductMeasure944 y):=by
  letI(i:Fin (n+1)):IsProbabilityMeasure (originalNativeNoiseMeasure944 (y i)):=
    originalNativeNoiseProbability944 (y i) (hy i)
  let E:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>SU2) 0
  have he:=measurePreserving_piFinSuccAbove (fun i=>originalNativeNoiseMeasure944 (y i)) 0
  have hsym:=he.symm E
  unfold originalNativeProductMeasure944
  simpa [E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.insertNth_zero'] using hsym

#print axioms originalNativeConsContinuous944
#print axioms originalNativeAverageFiniteLip944
#print axioms originalNativeFinProductSplit944
end
end XuGap
