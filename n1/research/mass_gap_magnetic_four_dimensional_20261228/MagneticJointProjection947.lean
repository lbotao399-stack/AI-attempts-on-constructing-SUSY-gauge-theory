import XuGap.MagneticKernelProjection947
import XuGap.MagneticLandauFiniteFubini947
namespace XuGap.MagneticJointProjection947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
open XuGap.MagneticKernelProjection947 XuGap.MagneticLandauFubini947 XuGap.MagneticLandauFiniteFubini947

variable {X Y I:Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype I]
variable (μ:Measure X) (ν:Measure Y) [SFinite μ] [SFinite ν]

omit [MeasurableSpace Y] [SFinite μ] in
theorem leftKernel_eq (ψ:I→X→ℂ) (f:X×Y→ℂ) (x:X) (y:Y) :
    leftGroundFinite μ ψ f (x,y)=kernelProj μ ψ (fun t=>f (t,y)) x := rfl

/-- True Fubini of the finite-slice orthogonal projection estimate:
the joint energy compares the SAME original input and the SAME second
input. Integrability and a.e. slices suffice. -/
theorem joint_kernel_two_input_bound (ψ:I→X→ℂ)
    (hψ:∀ i,MemLp (ψ i) 2 μ)
    (hb:Orthonormal ℂ (fun i=>(hψ i).toLp (ψ i)))
    (f g:X×Y→ℂ)
    (hf:MemLp f 2 (μ.prod ν)) (hg:MemLp g 2 (μ.prod ν))
    (hPf:MemLp (leftGroundFinite μ ψ f) 2 (μ.prod ν))
    (hPg:MemLp (leftGroundFinite μ ψ g) 2 (μ.prod ν))
    (hslice:∀ᵐ y ∂ν, MemLp (fun x=>f (x,y)) 2 μ ∧ MemLp (fun x=>g (x,y)) 2 μ) :
    (∫ z,‖f z-leftGroundFinite μ ψ g z‖^2 ∂(μ.prod ν)) ≤
      (∫ z,‖f z-leftGroundFinite μ ψ f z‖^2 ∂(μ.prod ν))+
      (∫ z,‖f z-g z‖^2 ∂(μ.prod ν)) := by
  have hL := (hf.sub hPg).integrable_norm_pow (by norm_num)
  have hR := (hf.sub hPf).integrable_norm_pow (by norm_num)
  have hD := (hf.sub hg).integrable_norm_pow (by norm_num)
  change Integrable (fun z=>‖f z-leftGroundFinite μ ψ g z‖^2) (μ.prod ν) at hL
  change Integrable (fun z=>‖f z-leftGroundFinite μ ψ f z‖^2) (μ.prod ν) at hR
  change Integrable (fun z=>‖f z-g z‖^2) (μ.prod ν) at hD
  rw [integral_prod_symm _ hL,integral_prod_symm _ hR,integral_prod_symm _ hD,
    ←integral_add hR.integral_prod_right hD.integral_prod_right]
  apply integral_mono_ae hL.integral_prod_right (hR.integral_prod_right.add hD.integral_prod_right)
  filter_upwards [hslice] with y hy
  have h := slice_kernel_two_input_bound μ ψ hψ hb (fun x=>f (x,y)) (fun x=>g (x,y)) hy.1 hy.2
  simp only [Pi.add_apply,leftKernel_eq]
  exact h

end
end XuGap.MagneticJointProjection947
#print axioms XuGap.MagneticJointProjection947.leftKernel_eq
#print axioms XuGap.MagneticJointProjection947.joint_kernel_two_input_bound
