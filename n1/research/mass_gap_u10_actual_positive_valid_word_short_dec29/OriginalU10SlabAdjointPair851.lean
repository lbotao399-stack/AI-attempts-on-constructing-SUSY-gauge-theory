import XuGap.OriginalU06PhysicalHeatAdjointSource851
import XuGap.OriginalU10SlabPhysicalRead851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
include hM in
/-- The exact original adjoint on the same physical positive heat kernel
swaps the two heat margins, keeps spatial position, and conjugates the
original field label. -/
theorem originalU10SlabKernelAdjointPair851 (i:ι) (l r d:ℝ)(hl:0≤l)(hr:0<r)(hd:0≤d)
    (y:Momentum)(u v:H):
    ⟪originalU10SlabPointKernel851 (M i) l r d y u,v⟫_ℂ=
      ⟪u,originalU10SlabPointKernel851 (M (F.conjugate i)) d r l y v⟫_ℂ:=by
  unfold originalU10SlabPointKernel851
  simp only [ContinuousLinearMap.mul_apply]
  rw [originalU06Heat_self851 hl,S.move_inner,
    ←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    originalU06PhysicalHeatAdjoint851 F M hM i r hr,S.move_inner,neg_neg,
    originalU06Heat_self851 hd]
variable {X:Type} [MeasurableSpace X] (μ:Measure X)
 (f:X→ℂ) (i:ι) (l r d:X→ℝ)(y:X→Momentum)
 (hl:∀ x,0≤l x)(hr:∀ x,0<r x)(hd:∀ x,0≤d x)
 (O B:H→L[ℂ]H)
 (hO:∀ u v:H,⟪u,O v⟫_ℂ=∫ x,f x*⟪u,originalU10SlabPointKernel851 (M i) (l x) (r x) (d x) (y x) v⟫_ℂ ∂μ)
 (hB:∀ u v:H,⟪u,B v⟫_ℂ=∫ x,conj (f x)*⟪u,originalU10SlabPointKernel851 (M (F.conjugate i)) (d x) (r x) (l x) (y x) v⟫_ℂ ∂μ)
include hM hl hr hd hO hB in
/-- Integrating the original reflected sample with swapped heat margins
gives exactly the Hilbert adjoint of the original bounded slab. No
independent reflected slab adjoint or new physical label. -/
theorem originalU10SlabAdjointPair851:
    ContinuousLinearMap.adjoint O=B:=by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,←inner_conj_symm,hO,hB,←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [map_mul,inner_conj_symm,
    originalU10SlabKernelAdjointPair851 F M hM i (l x) (r x) (d x) (hl x) (hr x) (hd x)]
#print axioms originalU10SlabKernelAdjointPair851
#print axioms originalU10SlabAdjointPair851
end
end XuGap.NativeSchwartz
