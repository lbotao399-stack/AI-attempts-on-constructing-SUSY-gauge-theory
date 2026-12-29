import XuGap.ActualCommonRNSpectralCompactAction
noncomputable section
open Set MeasureTheory Topology
open scoped CompactlySupported
namespace XuGap
def actualCompactComplexRe (f:C_c(FourMomentum,ℂ)):C_c(FourMomentum,ℝ) where
  toContinuousMap:=⟨fun p=>(f p).re,Complex.continuous_re.comp f.continuous⟩
  hasCompactSupport':=by
    change HasCompactSupport (Complex.re ∘ (f:FourMomentum→ℂ))
    exact f.hasCompactSupport.comp_left Complex.zero_re
def actualCompactComplexIm (f:C_c(FourMomentum,ℂ)):C_c(FourMomentum,ℝ) where
  toContinuousMap:=⟨fun p=>(f p).im,Complex.continuous_im.comp f.continuous⟩
  hasCompactSupport':=by
    change HasCompactSupport (Complex.im ∘ (f:FourMomentum→ℂ))
    exact f.hasCompactSupport.comp_left Complex.zero_im
theorem actualCompactComplex_bounded (f:C_c(FourMomentum,ℂ)):BoundedSymbol (⇑f):=by
  refine ⟨f.continuous.measurable,?_⟩
  obtain ⟨C,hC⟩:=f.hasCompactSupport.exists_bound_of_continuousOn f.continuous.continuousOn
  refine ⟨max C 0,fun p=>?_⟩
  by_cases hp:p∈tsupport f
  · exact (hC p hp).trans (le_max_left _ _)
  · rw [image_eq_zero_of_nmem_tsupport hp,norm_zero]
    exact le_max_right _ _

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H) (B:ℕ→H→L[ℂ]H)
 (hMem:∀ f:C_c(FourMomentum,ℝ),S.read (actualCompactRealSymbol f)∈closure (range B))
 (hA:∀ x y:closure (range B),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
 (hC:∀ c:ℂ,∀ x:closure (range B),c•(x:H→L[ℂ]H)∈closure (range B))
include hMem hA hC in
theorem actualCompactComplex_mem (f:C_c(FourMomentum,ℂ)):
    S.read (⇑f)∈closure (range B):=by
  have e:(f:FourMomentum→ℂ)=fun p=>actualCompactRealSymbol (actualCompactComplexRe f) p+Complex.I*actualCompactRealSymbol (actualCompactComplexIm f) p:=by
    funext p
    change f p=(f p).re+Complex.I*((f p).im:ℂ)
    rw [mul_comm,Complex.re_add_im]
  rw [e,S.read_addition (actualCompactRealSymbol_bounded _) ((actualCompactRealSymbol_bounded _).scale Complex.I),
    S.scale _ (actualCompactRealSymbol_bounded _)]
  exact hA ⟨_,hMem _⟩ ⟨_,hC Complex.I ⟨_,hMem _⟩⟩
#print axioms XuGap.actualCompactComplex_bounded
#print axioms XuGap.actualCompactComplex_mem
end XuGap
