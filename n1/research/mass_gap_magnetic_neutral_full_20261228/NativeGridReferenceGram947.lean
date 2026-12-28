import XuGap.NativeGridSmoothSampling947
import XuGap.NativeGridHaar947
import XuGap.MagneticGroundFrameActual947
namespace XuGap.NativeGridReferenceGram947
noncomputable section
open MeasureTheory Set
open scoped BigOperators InnerProductSpace ComplexConjugate
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridSmoothSampling947
open XuGap.NativeGridHaar947 XuGap.MagneticCoverDescent947
open XuGap.MagneticLandauNormIdentity947 XuGap.MagneticGroundFrameActual947 XuGap.MagneticGroundCover947
open XuGap.MagneticPhysicalSeam947

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact physical n^-2 on BOTH columns gives the true grid Gram
weight n^-4: no external normalization is inserted. -/
theorem native_sample_gram (n:ℕ) (f g:Position→E) :
    (∑ j:Site n,⟪nativeSample n f j,nativeSample n g j⟫_ℂ)=
      (1/(n:ℝ))^4 • ∑ j:Site n,⟪f (corner n j),g (corner n j)⟫_ℂ := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold nativeSample
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),inner_smul_real_left,inner_smul_real_right,smul_smul]
  congr 1
  ring

/-- Smooth grid Gram approaches the true continuum Gram at an actual
O(n^-1) rate for each fixed reference pair. -/
theorem native_smooth_gram_error (f g:Position→E)
    (hf:ContDiff ℝ 1 f) (hg:ContDiff ℝ 1 g) :
    ∃ C:ℝ,0≤C ∧ ∀ n:ℕ,0<n→
      ‖(∫ x,⟪f x,g x⟫_ℂ ∂unitMeasure)-
        ∑ j:Site n,⟪nativeSample n f j,nativeSample n g j⟫_ℂ‖≤C/(n:ℝ) := by
  obtain ⟨C,hC,h⟩:=smooth_sample_sum_error (fun x=>⟪f x,g x⟫_ℂ) (hf.inner ℂ hg)
  refine ⟨C,hC,fun n hn=>?_⟩
  rw [native_sample_gram]
  exact h n hn

/-- Physical Haar-to-cube integral is exact on the actual joint chart. -/
theorem chart_inner_integral (f g:HaarRect→E) (hf:Continuous f) (hg:Continuous g) :
    (∫ x,⟪f (chart x),g (chart x)⟫_ℂ ∂unitMeasure)=
      ∫ z,⟪f z,g z⟫_ℂ ∂(magMeasure.prod magMeasure) := by
  rw [←chart_measurePreserving.map_eq]
  have h : AEStronglyMeasurable (fun z:HaarRect=>⟪f z,g z⟫_ℂ) (Measure.map chart unitMeasure) :=
    (show Continuous (fun z:HaarRect=>⟪f z,g z⟫_ℂ) from hf.inner hg).aestronglyMeasurable
  exact (integral_map chart_measurePreserving.measurable.aemeasurable h).symm

end
end XuGap.NativeGridReferenceGram947
#print axioms XuGap.NativeGridReferenceGram947.native_sample_gram
#print axioms XuGap.NativeGridReferenceGram947.native_smooth_gram_error
#print axioms XuGap.NativeGridReferenceGram947.chart_inner_integral
