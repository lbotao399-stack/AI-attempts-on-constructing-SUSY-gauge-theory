import XuGap.MagneticProductKernelBound947
import XuGap.MagneticTensorKernel947
namespace XuGap.NeutralProductMean947
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal
open XuGap.MagneticLandauFubini947 XuGap.MagneticLandauFiniteFubini947
open XuGap.MagneticKernelProjection947 XuGap.MagneticProductKernelBound947 XuGap.MagneticTensorKernel947
open XuGap.MagneticBoundedKernel947

variable {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ:Measure X) (ν:Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def oneFrame (_i:Unit) (_x:X) : ℂ := 1

theorem oneFrame_memLp (i:Unit) : MemLp (oneFrame i : X→ℂ) 2 μ := memLp_const _

theorem oneFrame_orthonormal : Orthonormal ℂ (fun i:Unit=>(oneFrame_memLp μ i).toLp (oneFrame i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  cases i
  cases j
  rw [if_pos rfl,L2.inner_def]
  have he : (∫ x,⟪(oneFrame_memLp μ ()).toLp (oneFrame ()) x,
      (oneFrame_memLp μ ()).toLp (oneFrame ()) x⟫_ℂ ∂μ) =∫ _,(1:ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [(oneFrame_memLp μ ()).coeFn_toLp] with x hx
    rw [hx]
    simp [oneFrame]
  rw [he,integral_const]
  simp

def productMean (f:X×Y→ℂ) : ℂ := ∫ z,f z ∂(μ.prod ν)

def leftMean (f:X×Y→ℂ) (z:X×Y) : ℂ := ∫ x,f (x,z.2) ∂μ

def rightMean (f:X×Y→ℂ) (z:X×Y) : ℂ := ∫ y,f (z.1,y) ∂ν

omit [MeasurableSpace Y] [IsProbabilityMeasure μ] in
theorem left_one_eq (f:X×Y→ℂ) (z:X×Y) :
    leftGroundFinite μ (oneFrame:Unit→X→ℂ) f z=leftMean μ f z := by
  unfold leftGroundFinite groundLeft leftMean oneFrame
  simp

omit [MeasurableSpace X] [IsProbabilityMeasure ν] in
theorem right_one_eq (f:X×Y→ℂ) (z:X×Y) :
    rightGroundFinite ν (oneFrame:Unit→Y→ℂ) f z=rightMean ν f z := by
  unfold rightGroundFinite groundRight rightMean oneFrame
  simp

theorem common_one_eq (f:X×Y→ℂ) (hf:Measurable f) (C:ℝ) (hb:∀ z,‖f z‖≤C) (z:X×Y) :
    leftGroundFinite μ (oneFrame:Unit→X→ℂ) (rightGroundFinite ν (oneFrame:Unit→Y→ℂ) f) z =
      productMean μ ν f := by
  rw [bounded_common_kernel_tensor_eq μ ν oneFrame oneFrame f (fun _=>measurable_const)
      (fun _=>measurable_const) hf 1 1 C (by norm_num) (fun _ _=>by simp [oneFrame])
      (fun _ _=>by simp [oneFrame]) hb]
  unfold kernelProj oneFrame productMean
  simp

theorem product_mean_complement_bound (f:X×Y→ℂ) (hf:Measurable f) (C:ℝ) (hb:∀ z,‖f z‖≤C) :
    (∫ z,‖f z-productMean μ ν f‖^2 ∂(μ.prod ν)) ≤
      (∫ z,‖f z-leftMean μ f z‖^2 ∂(μ.prod ν))+
      (∫ z,‖f z-rightMean ν f z‖^2 ∂(μ.prod ν)) := by
  have h := bounded_product_projection_bound μ ν oneFrame oneFrame (fun _=>measurable_const)
    (fun _=>measurable_const) (oneFrame_memLp μ) (oneFrame_orthonormal μ) f hf 1 1 C
    (by norm_num) (by norm_num) (fun _ _=>by simp [oneFrame]) (fun _ _=>by simp [oneFrame]) hb
  simp_rw [common_one_eq μ ν f hf C hb,left_one_eq,right_one_eq] at h
  exact h

theorem leftMean_memLp (f:X×Y→ℂ) (hf:Measurable f) (C:ℝ) (hb:∀ z,‖f z‖≤C) :
    MemLp (leftMean μ f) 2 (μ.prod ν) := by
  have he : leftMean μ f=leftGroundFinite μ (oneFrame:Unit→X→ℂ) f := by
    funext z; exact (left_one_eq μ f z).symm
  rw [he]
  exact MemLp.of_bound (left_measurable μ oneFrame (fun _=>measurable_const) f hf).aestronglyMeasurable _
    (Filter.Eventually.of_forall (left_bound μ oneFrame f 1 C (by norm_num)
      (fun _ _=>by simp [oneFrame]) hb))

theorem rightMean_memLp (f:X×Y→ℂ) (hf:Measurable f) (C:ℝ) (hb:∀ z,‖f z‖≤C) :
    MemLp (rightMean ν f) 2 (μ.prod ν) := by
  have he : rightMean ν f=rightGroundFinite ν (oneFrame:Unit→Y→ℂ) f := by
    funext z; exact (right_one_eq ν f z).symm
  rw [he]
  exact MemLp.of_bound (right_measurable ν oneFrame (fun _=>measurable_const) f hf).aestronglyMeasurable _
    (Filter.Eventually.of_forall (right_bound ν oneFrame f 1 C (by norm_num)
      (fun _ _=>by simp [oneFrame]) hb))

/-- Tensorization of the true constant-mode floor: all conditional
means and joint projection are actual integral kernels, and only the
given physical slice energy inequalities are used. -/
theorem product_mean_floor (f:X×Y→ℂ) (hf:Measurable f) (C:ℝ) (hb:∀ z,‖f z‖≤C)
    (eL eR:X×Y→ℝ) (hL:Integrable eL (μ.prod ν)) (hR:Integrable eR (μ.prod ν))
    (g:ℝ) (hg:0≤g)
    (hl:∀ᵐ y ∂ν,g*(∫ x,‖f (x,y)-leftMean μ f (x,y)‖^2 ∂μ)≤∫ x,eL (x,y) ∂μ)
    (hr:∀ᵐ x ∂μ,g*(∫ y,‖f (x,y)-rightMean ν f (x,y)‖^2 ∂ν)≤∫ y,eR (x,y) ∂ν) :
    g*(∫ z,‖f z-productMean μ ν f‖^2 ∂(μ.prod ν)) ≤
      (∫ z,eL z ∂(μ.prod ν))+(∫ z,eR z ∂(μ.prod ν)) := by
  have hf2 : MemLp f 2 (μ.prod ν) := MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hb)
  have hLi := (hf2.sub (leftMean_memLp μ ν f hf C hb)).integrable_norm_pow (by norm_num)
  have hRi := (hf2.sub (rightMean_memLp μ ν f hf C hb)).integrable_norm_pow (by norm_num)
  change Integrable (fun z=>‖f z-leftMean μ f z‖^2) (μ.prod ν) at hLi
  change Integrable (fun z=>‖f z-rightMean ν f z‖^2) (μ.prod ν) at hRi
  have hleft : g*(∫ z,‖f z-leftMean μ f z‖^2 ∂(μ.prod ν))≤∫ z,eL z ∂(μ.prod ν) := by
    rw [integral_prod_symm _ hLi,integral_prod_symm _ hL,←integral_const_mul]
    exact integral_mono_ae (hLi.integral_prod_right.const_mul _) hL.integral_prod_right hl
  have hright : g*(∫ z,‖f z-rightMean ν f z‖^2 ∂(μ.prod ν))≤∫ z,eR z ∂(μ.prod ν) := by
    rw [integral_prod _ hRi,integral_prod _ hR,←integral_const_mul]
    exact integral_mono_ae (hRi.integral_prod_left.const_mul _) hR.integral_prod_left hr
  have h := mul_le_mul_of_nonneg_left (product_mean_complement_bound μ ν f hf C hb) hg
  rw [mul_add] at h
  exact h.trans (add_le_add hleft hright)

end
end XuGap.NeutralProductMean947
#print axioms XuGap.NeutralProductMean947.oneFrame_memLp
#print axioms XuGap.NeutralProductMean947.oneFrame_orthonormal
#print axioms XuGap.NeutralProductMean947.left_one_eq
#print axioms XuGap.NeutralProductMean947.right_one_eq
#print axioms XuGap.NeutralProductMean947.common_one_eq
#print axioms XuGap.NeutralProductMean947.product_mean_complement_bound
#print axioms XuGap.NeutralProductMean947.leftMean_memLp
#print axioms XuGap.NeutralProductMean947.rightMean_memLp
#print axioms XuGap.NeutralProductMean947.product_mean_floor
