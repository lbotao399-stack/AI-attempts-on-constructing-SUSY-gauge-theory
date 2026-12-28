import XuGap.MagneticProductKernelBound947
namespace XuGap.MagneticTensorKernel947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
open XuGap.MagneticLandauFubini947 XuGap.MagneticLandauFiniteFubini947
open XuGap.MagneticKernelProjection947
variable {X Y I J:Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [Fintype J]
variable (μ:Measure X) (ν:Measure Y) [SFinite μ] [SFinite ν]

/-- The common physical finite kernel is not just a commuting pair:
it is the actual tensor-frame projection with joint Haar coefficients.
A single original weighted joint integrability hypothesis supplies
all intermediate sums, including exceptional slices. -/
theorem common_kernel_tensor_eq (ψ:I→X→ℂ) (χ:J→Y→ℂ) (f:X×Y→ℂ)
    (h:∀ i j,Integrable (fun z:X×Y=>star (ψ i z.1)*star (χ j z.2)*f z) (μ.prod ν))
    (z:X×Y) :
    leftGroundFinite μ ψ (rightGroundFinite ν χ f) z =
      kernelProj (μ.prod ν) (fun p:I×J=>fun w:X×Y=>ψ p.1 w.1*χ p.2 w.2) f z := by
  let K (i:I) (j:J) : X×Y→ℂ := fun w=>star (ψ i w.1)*star (χ j w.2)*f w
  have he (i:I) (j:J) :
      (fun x=>star (ψ i x)*groundRight ν (χ j) f (x,z.2)) =
      fun x=>χ j z.2*(∫ y,K i j (x,y) ∂ν) := by
    funext x
    unfold groundRight K
    rw [←integral_const_mul,←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  have hi (i:I) (j:J) :
      Integrable (fun x=>star (ψ i x)*groundRight ν (χ j) f (x,z.2)) μ := by
    rw [he]
    exact (h i j).integral_prod_left.const_mul _
  have hsum (i:I) : groundLeft μ (ψ i) (rightGroundFinite ν χ f) z =
      ∑ j, ψ i z.1*χ j z.2*(∫ w,K i j w ∂(μ.prod ν)) := by
    unfold groundLeft rightGroundFinite
    simp_rw [Finset.mul_sum]
    rw [integral_finset_sum _ (fun j _=>hi i j),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he,integral_const_mul,←integral_prod _ (h i j)]
    ring
  unfold leftGroundFinite kernelProj
  rw [←Finset.univ_product_univ,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [hsum]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  apply integral_congr_ae
  filter_upwards [] with w
  unfold K
  rw [star_mul]
  ring

omit [SFinite μ] [SFinite ν] in
/-- Bounded actual fields on the finite physical Haar measure discharge
the tensor identity's entire weighted joint integrability requirement. -/
theorem bounded_common_kernel_tensor_eq [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ψ:I→X→ℂ) (χ:J→Y→ℂ) (f:X×Y→ℂ)
    (hψ:∀ i,Measurable (ψ i)) (hχ:∀ j,Measurable (χ j)) (hf:Measurable f)
    (C D A:ℝ) (hC:0≤C) (hbψ:∀ i x,‖ψ i x‖≤C) (hbχ:∀ j y,‖χ j y‖≤D)
    (hbf:∀ z,‖f z‖≤A) (z:X×Y) :
    leftGroundFinite μ ψ (rightGroundFinite ν χ f) z =
      kernelProj (μ.prod ν) (fun p:I×J=>fun w:X×Y=>ψ p.1 w.1*χ p.2 w.2) f z := by
  have hf2 : MemLp f 2 (μ.prod ν) := MemLp.of_bound hf.aestronglyMeasurable A (Filter.Eventually.of_forall hbf)
  apply common_kernel_tensor_eq μ ν ψ χ f _ z
  intro i j
  exact ground_kernel_integrable μ ν (ψ i) (χ j) f (hψ i) (hχ j) C D hC (hbψ i) (hbχ j) hf2

end
end XuGap.MagneticTensorKernel947
#print axioms XuGap.MagneticTensorKernel947.common_kernel_tensor_eq
#print axioms XuGap.MagneticTensorKernel947.bounded_common_kernel_tensor_eq
