import ActualFreeConcreteRadial432
import ActualRadialTaylorLite432
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Exact radial scaling of the actual free covariance contractions.
No-local, spinor, curvature and double local contraction degrees
are 0,3,4,7; physical flux prefactor r^(3−d) follows from actual
ordinary derivative and four-dimensional Haar scaling. -/
namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Filter Set LinearJets.RadialGaussian
open scoped BigOperators ContDiff
noncomputable section

def SingularDegree (K : E4→ℂ) (d : ℕ) : Prop :=
  ∀ r>0,∀ u:E4,u≠0→K (r•u)=K u/(r:ℂ)^d

theorem singular_const : SingularDegree (fun _=>1) 0 := by
  intro r hr u hu
  simp

theorem singular_product {K L : E4→ℂ} {d e : ℕ}
    (hK : SingularDegree K d) (hL : SingularDegree L e) :
    SingularDegree (fun x=>K x*L x) (d+e) := by
  intro r hr u hu
  rw [hK r hr u hu,hL r hr u hu,pow_add]
  ring

theorem oldCoords_smul (r : ℝ) (x : E4) :
    oldCoords (r•x)=r•oldCoords x := by
  funext i
  rfl

theorem normSq_smul (r : ℝ) (x : R4) : normSq (r•x)=r^2*normSq x := by
  unfold normSq
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,pow_two]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem physical_spinor_degree (a b : Fin 4) :
    SingularDegree (fun x=>spinorKernel a b (oldCoords x)) 3 := by
  intro r hr u hu
  rw [oldCoords_smul]
  unfold spinorKernel
  rw [normSq_smul]
  have hx : normSq (oldCoords u)≠0 :=
    (normSq_pos _ (fun e=>hu (oldCoords_injective (by simpa using e)))).ne'
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  simp [Finset.mul_sum]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne',Complex.ofReal_ne_zero.mpr hx]
  ring

theorem greenHessian_degree (x : R4) (hx : x≠0) (r : ℝ) (hr : 0<r) (a b : Fin 4) :
    greenHessian (r•x) a b=greenHessian x a b/(r:ℂ)^4 := by
  unfold greenHessian
  rw [normSq_smul]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne',
    Complex.ofReal_ne_zero.mpr (normSq_pos x hx).ne']
  ring

theorem physical_curvature_degree (a b c d : Fin 4) :
    SingularDegree (fun x=>curvatureKernel a b c d (oldCoords x)) 4 := by
  intro r hr u hu
  rw [oldCoords_smul]
  have hx : oldCoords u≠0 := fun e=>hu (oldCoords_injective (by simpa using e))
  have hs : r•oldCoords u≠0 := smul_ne_zero hr.ne' hx
  rw [curvature_hessian _ (normSq_pos _ hs).ne',curvature_hessian _ (normSq_pos _ hx).ne']
  simp_rw [greenHessian_degree _ hx r hr]
  ring

def baseRadialDerivative (μ : Fin 4) (u:E4) : ℂ :=
  (deriv fluxChi ‖u‖*(u (μ+1)/‖u‖):ℝ)

theorem radial_derivative_scaling (x u : E4) (hu:u≠0) (r:ℝ) (hr:0<r) (μ:Fin 4) :
    profile [μ] (actualRadialCutoff x r hr) (x+r•u)=baseRadialDerivative μ u/(r:ℂ) := by
  have hz : x+r•u≠x := by
    intro h; apply smul_ne_zero hr.ne' hu
    exact add_left_cancel (h.trans (add_zero x).symm)
  rw [radialCutoff_derivative x _ r hr hz,baseRadialDerivative]
  simp only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
    PiLp.smul_apply,smul_eq_mul]
  have hu' : ‖u‖≠0 := norm_ne_zero_iff.mpr hu
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne',Complex.ofReal_ne_zero.mpr hu']
  ring

/-- Literal source scale for one fixed contraction pattern. The
physical residual exterior coefficient stays F(x+r u), never
is silently evaluated at x before taking the Taylor limit. -/
theorem radialFluxScale (x:E4) (r:ℝ) (hr:0<r) (μ:Fin 4)
    (K F : E4→ℂ) (d:ℕ) (hK:SingularDegree K d) :
    (∫ z:E4,profile [μ] (actualRadialCutoff x r hr) z*K (z-x)*F z)=
      ((r:ℂ)^3/(r:ℂ)^d)*
       ∫ u:E4,baseRadialDerivative μ u*K u*F (x+r•u) := by
  let G : E4→ℂ := fun z=>profile [μ] (actualRadialCutoff x r hr) z*K (z-x)*F z
  have he := Measure.integral_comp_smul_of_nonneg (volume : Measure E4)
    (fun z=>G (x+z)) r hr.le
  rw [show Module.finrank ℝ E4=4 by simp [E4],
    integral_add_left_eq_self x] at he
  have hscale :
      (∫ z:E4,G z)=((r:ℂ)^4)*(∫ u:E4,G (x+r•u)) := by
    rw [he,Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  rw [hscale]
  have hval :
      (∫ u:E4,G (x+r•u))=
        (((r:ℂ)*(r:ℂ)^d)⁻¹)*
        ∫ u:E4,baseRadialDerivative μ u*K u*F (x+r•u) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_ne (0:E4)] with u hu
    unfold G
    rw [radial_derivative_scaling x u hu r hr μ,add_sub_cancel_left,hK r hr u hu]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  rw [hval]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  ring

end
end ChargeCalibration

#print axioms ChargeCalibration.physical_spinor_degree
#print axioms ChargeCalibration.physical_curvature_degree
#print axioms ChargeCalibration.radialFluxScale
