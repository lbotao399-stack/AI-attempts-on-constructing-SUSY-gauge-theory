import XuGap.ActualCenterSimpleDensity
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace XuGap
variable {H X:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
 (T:C(X,ℂ)→⋆ₐ[ℂ](H→L[ℂ]H)) (hT:∀ f:C(X,ℂ),‖T f‖≤‖f‖)
 (w:ℕ→H) (hw:DenseRange w) (v:H) (i0:ℕ) (hi0:w i0=v)
include hi0 in
theorem actualCenterComplexSimpleDensity (f:C(X,ℂ)):
    T f v∈(actualCenterSimpleSpan T hT w hw v).topologicalClosure:=by
  let r:C_c(X,ℝ):=⟨⟨fun x=>(f x).re,Complex.continuous_re.comp f.continuous⟩,HasCompactSupport.of_compactSpace _⟩
  let s:C_c(X,ℝ):=⟨⟨fun x=>(f x).im,Complex.continuous_im.comp f.continuous⟩,HasCompactSupport.of_compactSpace _⟩
  have he:f=actualCenterRealContinuous r+Complex.I•actualCenterRealContinuous s:=by
    ext x
    change f x=((f x).re:ℂ)+Complex.I*((f x).im:ℂ)
    simpa only [mul_comm Complex.I] using (Complex.re_add_im (f x)).symm
  rw [he,map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  have hr:=actualCenterRealSimpleDensity T hT w hw v i0 hi0 r
  have hs:=actualCenterRealSimpleDensity T hT w hw v i0 hi0 s
  exact Submodule.add_mem _ hr (Submodule.smul_mem _ _ hs)
#print axioms XuGap.actualCenterComplexSimpleDensity
end XuGap
