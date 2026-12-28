import XuGap.BoostPatch
import Mathlib.Analysis.Fourier.FourierTransform
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap FourierTransform ComplexConjugate InnerProductSpace
namespace XuGap

theorem actualInverseKernel_transform (f : 𝓢(Momentum,ℂ)) (k : Momentum) :
    𝓕 (⇑(inverseKernel f)) k=f k := by
  rw [← SchwartzMap.fourierTransformCLE_apply ℂ,inverseKernel,ContinuousLinearEquiv.apply_symm_apply]

theorem actualInverseKernel_inverse (f : 𝓢(Momentum,ℂ)) (k : Momentum) :
    inverseKernel f k=𝓕⁻ (⇑f) k := by
  rw [inverseKernel,SchwartzMap.fourierTransformCLE_symm_apply]

theorem actualFourier_inverse_product (f g : 𝓢(Momentum,ℂ)) (k : Momentum) :
    𝓕 (fun x=>inverseKernel f x*inverseKernel g x) k =
      ∫ p, f p*g (k-p) := by
  let d (x : Momentum) := Complex.exp ((↑(-2*π*⟪x,k⟫_ℝ):ℂ)*Complex.I)*inverseKernel g x
  have hp (x:Momentum) : ‖Complex.exp ((↑(-2*π*⟪x,k⟫_ℝ):ℂ)*Complex.I)‖=1 := by
    rw [Complex.norm_exp]
    simp
  have hd : Integrable d := by
    refine (inverseKernel g).integrable.norm.mono' ?_ (Eventually.of_forall fun x=> ?_)
    · exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const)) |>.mul continuous_const)).mul
        (inverseKernel g).continuous).aestronglyMeasurable
    · unfold d
      rw [norm_mul,hp,one_mul]
  have hflip : (-(innerₗ Momentum)).flip = -(innerₗ Momentum) := by
    ext a b
    change -⟪b,a⟫_ℝ = -⟪a,b⟫_ℝ
    rw [real_inner_comm]
  have hF := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e:=Real.fourierChar) (L:=-(innerₗ Momentum)) (μ:=volume) (ν:=volume)
    Real.continuous_fourierChar (show Continuous (fun p:Momentum×Momentum=>(-(innerₗ Momentum)) p.1 p.2) by
      simpa only [LinearMap.neg_apply] using (continuous_fst.inner continuous_snd : Continuous (fun p:Momentum×Momentum=>⟪p.1,p.2⟫_ℝ)).neg)
    f.integrable hd
  rw [hflip] at hF
  change (∫ x, (𝓕⁻ (⇑f) x) • d x) = ∫ p, f p • (𝓕⁻ d p) at hF
  have he (p : Momentum) : 𝓕⁻ d p=g (k-p) := by
    rw [← actualInverseKernel_transform g,Real.fourierIntegral_eq',Real.fourierIntegralInv_eq']
    apply integral_congr_ae
    filter_upwards with x
    unfold d
    simp only [smul_eq_mul]
    rw [← mul_assoc,← Complex.exp_add]
    congr 1
    rw [inner_sub_right]
    push_cast
    ring_nf
  simp_rw [← actualInverseKernel_inverse,he,smul_eq_mul] at hF
  rw [Real.fourierIntegral_eq']
  refine Eq.trans ?_ hF
  apply integral_congr_ae
  filter_upwards with x
  unfold d
  rw [smul_eq_mul,mul_left_comm]

theorem actualFourier_inverse_product_support (f g : 𝓢(Momentum,ℂ))
    (hf : ∀ k, f k≠0→‖k‖≤1) (hg : ∀ k,g k≠0→‖k‖≤1)
    (k : Momentum) (hk : 2<‖k‖) :
    𝓕 (fun x=>inverseKernel f x*inverseKernel g x) k=0 := by
  rw [actualFourier_inverse_product]
  have hz (p:Momentum) : f p*g (k-p)=0 := by
    by_contra! h
    have h1 := hf p (left_ne_zero_of_mul h)
    have h2 := hg (k-p) (right_ne_zero_of_mul h)
    have h3 := norm_add_le p (k-p)
    rw [add_comm p,sub_add_cancel] at h3
    linarith
  simp_rw [hz,integral_zero]

#print axioms XuGap.actualInverseKernel_transform
#print axioms XuGap.actualInverseKernel_inverse
#print axioms XuGap.actualFourier_inverse_product
#print axioms XuGap.actualFourier_inverse_product_support
end XuGap