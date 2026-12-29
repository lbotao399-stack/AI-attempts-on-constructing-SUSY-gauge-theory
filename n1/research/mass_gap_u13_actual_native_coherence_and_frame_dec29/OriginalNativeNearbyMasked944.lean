import XuGap.OriginalNativeNearbyRoster944

namespace XuGap
noncomputable section
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 gaugeHaar)
set_option maxHeartbeats 1500000

def originalNativeMixedKernel944 {I:Type} [Fintype I] [DecidableEq I]
    (S:Finset I) (y:ℝ) (q r v:I→SU2):ℝ :=
  ∏ i, if i∈S then originalNativeBondDensity944 (2*y) (r i) (v i)
    else originalNativeBondDensity944 y (q i) (v i)

/-- Change only the actual selected links. Every other raw likelihood
factor stays literally the same, even if the tested observable uses
the full roster. No volume factor for unchanged links. -/
theorem originalNativeNearbyMasked944 {I:Type} [Fintype I] [DecidableEq I]
    (S:Finset I) (y:ℝ) (hy:1 ≤ y) (q r v:I→SU2) (c:I→ℝ)
    (hnear:∀ i∈S,y*originalNativeBondPrice944 (r i*(q i)⁻¹)≤c i)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z):
    Real.exp (-2*∑ i∈S,c i)*(originalNearbyConstant944⁻¹)^S.card*
      originalNativeMixedKernel944 S y q r v≤
      ∏ i,originalNativeBondDensity944 y (q i) (v i):=by
  have hc:0 < originalNearbyConstant944:=(originalNativeBondDoubleRatio944 y hy hrad).1
  let D:=Real.exp (-2*∑ i∈S,c i)*(originalNearbyConstant944⁻¹)^S.card
  have hD:0≤D:=mul_nonneg (Real.exp_nonneg _) (pow_nonneg (inv_nonneg.mpr hc.le) _)
  have hS : D*(∏ i∈S,originalNativeBondDensity944 (2*y) (r i) (v i))≤
      ∏ i∈S,originalNativeBondDensity944 y (q i) (v i):=by
    have hpt:=Finset.prod_le_prod (s:=S)
      (f:=fun i=>Real.exp (-2*c i)*originalNearbyConstant944⁻¹*
        originalNativeBondDensity944 (2*y) (r i) (v i))
      (g:=fun i=>originalNativeBondDensity944 y (q i) (v i))
      (fun i _=>mul_nonneg (mul_nonneg (Real.exp_nonneg _) (inv_nonneg.mpr hc.le))
        (originalNativeBondDensityPositive944 (2*y) (by linarith) _ _).le)
      (fun i hi=>originalNativeBondNearbyDensity944 y (c i) hy (q i) (r i) (v i)
        (hnear i hi) (originalNativeChordTriangle944 (v i) (q i) (r i)) hrad)
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,←Real.exp_sum,←Finset.mul_sum,Finset.prod_const] at hpt
    exact hpt
  let T:=Finset.univ \ S
  have hT:0≤∏ i∈T,originalNativeBondDensity944 y (q i) (v i):=
    Finset.prod_nonneg (fun i _=>(originalNativeBondDensityPositive944 y (by linarith) _ _).le)
  have hfull:originalNativeMixedKernel944 S y q r v=
    (∏ i∈S,originalNativeBondDensity944 (2*y) (r i) (v i))*
      (∏ i∈T,originalNativeBondDensity944 y (q i) (v i)):=by
    unfold originalNativeMixedKernel944
    rw [←Finset.prod_sdiff (Finset.subset_univ S),mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp [hi]
    · apply Finset.prod_congr rfl
      intro i hi
      simp [(Finset.mem_sdiff.mp hi).2]
  change D*originalNativeMixedKernel944 S y q r v≤_
  rw [hfull,←mul_assoc]
  calc
    _≤(∏ i∈S,originalNativeBondDensity944 y (q i) (v i))*
      (∏ i∈T,originalNativeBondDensity944 y (q i) (v i)):=mul_le_mul_of_nonneg_right hS hT
    _=_:=by rw [mul_comm];exact Finset.prod_sdiff (Finset.subset_univ S)

/-- Same full physical read: all omitted raw links can still enter f,
so no imposed locality/integrating-away assumption for f itself. -/
theorem originalNativeNearbyMaskedRead944 {I:Type} [Fintype I] [DecidableEq I]
    (S:Finset I) (y:ℝ) (hy:1 ≤ y) (q r:I→SU2) (c:I→ℝ)
    (hnear:∀ i∈S,y*originalNativeBondPrice944 (r i*(q i)⁻¹)≤c i)
    (hrad:∀ z:ℝ,originalNativeBondZ944 z=(2/Real.pi)*originalCompactNoiseZ944 z)
    (f:(I→SU2)→ℝ) (hp:∀ v,0≤f v)
    (hq:Integrable (fun v=>f v*(∏ i,originalNativeBondDensity944 y (q i) (v i))) (Measure.pi fun _=>gaugeHaar))
    (hr:Integrable (fun v=>f v*originalNativeMixedKernel944 S y q r v) (Measure.pi fun _=>gaugeHaar)):
    Real.exp (-2*∑ i∈S,c i)*(originalNearbyConstant944⁻¹)^S.card*
      (∫ v,f v*originalNativeMixedKernel944 S y q r v ∂(Measure.pi fun _=>gaugeHaar))≤
      ∫ v,f v*(∏ i,originalNativeBondDensity944 y (q i) (v i)) ∂(Measure.pi fun _=>gaugeHaar):=by
  let D:=Real.exp (-2*∑ i∈S,c i)*(originalNearbyConstant944⁻¹)^S.card
  change D*(∫ v,f v*originalNativeMixedKernel944 S y q r v ∂(Measure.pi fun _=>gaugeHaar))≤_
  rw [←integral_const_mul]
  refine integral_mono (hr.const_mul D) hq fun v=>?_
  calc
    _=f v*(D*originalNativeMixedKernel944 S y q r v):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (originalNativeNearbyMasked944 S y hy q r v c hnear hrad) (hp v)

#print axioms originalNativeNearbyMasked944
#print axioms originalNativeNearbyMaskedRead944
end
end XuGap
