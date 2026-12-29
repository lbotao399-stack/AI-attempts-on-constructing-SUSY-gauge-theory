import XuGap.OriginalU06RawSlabColumn851
import XuGap.ActualCommonRNBoundedSlabHeat
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
open Set
variable {V H:Type} [AddCommGroup V] [Module ℂ V]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 (R:V→ₗ[ℂ]H) (hDense:Dense (↑(LinearMap.range R):Set H))
 (O:H→L[ℂ]H) (A B:Module.End ℂ V)
 (hRead:∀ u v:V,⟪R u,O (R v)⟫_ℂ=⟪R u,R (A v)⟫_ℂ)
 (hAdj:∀ u v:V,⟪R (A u),R v⟫_ℂ=⟪R u,R (B v)⟫_ℂ)
include hDense hRead in
omit [CompleteSpace H] in
/-- The original bounded physical slab, on the same dense OS words, is
exactly the literal positive-time prepend and shift; not a new operator. -/
theorem originalU10SlabOSForward851 (v:V):O (R v)=R (A v):=by
  apply sub_eq_zero.mp
  apply hDense.eq_zero_of_inner_right (𝕜:=ℂ)
  intro w
  obtain ⟨u,hu⟩:=w.property
  rw [←hu,inner_sub_right,sub_eq_zero,hRead]
include hDense hRead hAdj in
theorem originalU10SlabOSBack851 (v:V):ContinuousLinearMap.adjoint O (R v)=R (B v):=by
  apply sub_eq_zero.mp
  apply hDense.eq_zero_of_inner_right (𝕜:=ℂ)
  intro w
  obtain ⟨u,hu⟩:=w.property
  rw [←hu,inner_sub_right,sub_eq_zero,ContinuousLinearMap.adjoint_inner_right,
    originalU10SlabOSForward851 R hDense O A hRead,hAdj]
include hDense hRead hAdj in
theorem originalU10SlabOSPair851 (v:V):
    ContinuousLinearMap.adjoint O (O (R v))=R (B (A v)):=by
  rw [originalU10SlabOSForward851 R hDense O A hRead,
    originalU10SlabOSBack851 R hDense O A B hRead hAdj]
variable (S:JointSpectrum H) (T:ℝ→Module.End ℂ V)
 (hHeat:∀ t:ℝ,0≤t→∀ v:V,S.read (actualPhysicalHeatSymbol t) (R v)=R (T t v))
include hDense hRead in
omit [CompleteSpace H] in
theorem originalU10SlabOSTwo851 (v:V):
    ‖O (R v)‖^2=(⟪R (A v),R (A v)⟫_ℂ).re:=by
  rw [originalU10SlabOSForward851 R hDense O A hRead,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl
include hDense hRead hAdj hHeat in
/-- The actual four-field read after a fixed Euclidean shift: B is the
reflection-reversed slab on precisely the original word, not a new fit. -/
theorem originalU10SlabOSFour851 (v:V) (t:ℝ)(ht:0≤t):
    ‖S.read (actualPhysicalHeatSymbol t) (ContinuousLinearMap.adjoint O (O (R v)))‖^2=
      (⟪R (T t (B (A v))),R (T t (B (A v)))⟫_ℂ).re:=by
  rw [originalU10SlabOSPair851 R hDense O A B hRead hAdj,hHeat t ht,norm_sq_eq_re_inner (𝕜:=ℂ)]
  rfl
#print axioms originalU10SlabOSForward851
#print axioms originalU10SlabOSBack851
#print axioms originalU10SlabOSPair851
#print axioms originalU10SlabOSTwo851
#print axioms originalU10SlabOSFour851
end
end XuGap.NativeSchwartz
