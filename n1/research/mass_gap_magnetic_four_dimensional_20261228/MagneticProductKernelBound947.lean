import XuGap.MagneticBoundedKernel947
namespace XuGap.MagneticProductKernelBound947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
open XuGap.MagneticKernelProjection947 XuGap.MagneticLandauFubini947 XuGap.MagneticLandauFiniteFubini947
open XuGap.MagneticJointProjection947 XuGap.MagneticBoundedKernel947

variable {X Y I J:Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [Fintype J]
variable (μ:Measure X) (ν:Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- All L² and slice assumptions in the joint partial-projection estimate
are discharged for actual bounded measurable input and finite theta
frames. The measure remains the original product throughout. -/
theorem bounded_product_projection_bound
    (ψ:I→X→ℂ) (χ:J→Y→ℂ) (hψ:∀ i,Measurable (ψ i)) (hχ:∀ j,Measurable (χ j))
    (hψ2:∀ i,MemLp (ψ i) 2 μ) (hb:Orthonormal ℂ (fun i=>(hψ2 i).toLp (ψ i)))
    (f:X×Y→ℂ) (hf:Measurable f)
    (C D A:ℝ) (hC:0≤C) (hD:0≤D)
    (hbψ:∀ i x,‖ψ i x‖≤C) (hbχ:∀ j y,‖χ j y‖≤D)
    (hbf:∀ z,‖f z‖≤A) :
    (∫ z,‖f z-leftGroundFinite μ ψ (rightGroundFinite ν χ f) z‖^2 ∂(μ.prod ν)) ≤
      (∫ z,‖f z-leftGroundFinite μ ψ f z‖^2 ∂(μ.prod ν))+
      (∫ z,‖f z-rightGroundFinite ν χ f z‖^2 ∂(μ.prod ν)) := by
  let g := rightGroundFinite ν χ f
  let B := (Fintype.card J:ℝ)*(D*(D*A*ν.real Set.univ))
  have hgm : Measurable g := right_measurable ν χ hχ f hf
  have hgb : ∀ z,‖g z‖≤B := right_bound ν χ f D A hD hbχ hbf
  have hf2 : MemLp f 2 (μ.prod ν) := MemLp.of_bound hf.aestronglyMeasurable A (Filter.Eventually.of_forall hbf)
  have hg2 : MemLp g 2 (μ.prod ν) := MemLp.of_bound hgm.aestronglyMeasurable B (Filter.Eventually.of_forall hgb)
  have hPf : MemLp (leftGroundFinite μ ψ f) 2 (μ.prod ν) :=
    MemLp.of_bound (left_measurable μ ψ hψ f hf).aestronglyMeasurable _
      (Filter.Eventually.of_forall (left_bound μ ψ f C A hC hbψ hbf))
  have hPg : MemLp (leftGroundFinite μ ψ g) 2 (μ.prod ν) :=
    MemLp.of_bound (left_measurable μ ψ hψ g hgm).aestronglyMeasurable _
      (Filter.Eventually.of_forall (left_bound μ ψ g C B hC hbψ hgb))
  have hs : ∀ᵐ y ∂ν, MemLp (fun x=>f (x,y)) 2 μ ∧ MemLp (fun x=>g (x,y)) 2 μ := by
    filter_upwards [] with y
    exact ⟨MemLp.of_bound (hf.comp measurable_prodMk_right).aestronglyMeasurable A
      (Filter.Eventually.of_forall (fun x=>hbf (x,y))),
      MemLp.of_bound (hgm.comp measurable_prodMk_right).aestronglyMeasurable B
      (Filter.Eventually.of_forall (fun x=>hgb (x,y)))⟩
  exact joint_kernel_two_input_bound μ ν ψ hψ2 hb f g hf2 hg2 hPf hPg hs

/-- No exceptional fiber hypothesis is needed to commute the two finite
kernels: boundedness and finite physical Haar mass pay all joint
weighted-integral assumptions. -/
theorem bounded_product_projections_commute
    (ψ:I→X→ℂ) (χ:J→Y→ℂ) (hψ:∀ i,Measurable (ψ i)) (hχ:∀ j,Measurable (χ j))
    (f:X×Y→ℂ) (hf:Measurable f)
    (C D A:ℝ) (hC:0≤C)
    (hbψ:∀ i x,‖ψ i x‖≤C) (hbχ:∀ j y,‖χ j y‖≤D)
    (hbf:∀ z,‖f z‖≤A) (z:X×Y) :
    leftGroundFinite μ ψ (rightGroundFinite ν χ f) z =
      rightGroundFinite ν χ (leftGroundFinite μ ψ f) z := by
  have hf2 : MemLp f 2 (μ.prod ν) := MemLp.of_bound hf.aestronglyMeasurable A (Filter.Eventually.of_forall hbf)
  apply finite_ground_projections_commute μ ν ψ χ f _ z
  intro i j
  exact ground_kernel_integrable μ ν (ψ i) (χ j) f (hψ i) (hχ j) C D hC (hbψ i) (hbχ j) hf2

end
end XuGap.MagneticProductKernelBound947
#print axioms XuGap.MagneticProductKernelBound947.bounded_product_projection_bound
#print axioms XuGap.MagneticProductKernelBound947.bounded_product_projections_commute
