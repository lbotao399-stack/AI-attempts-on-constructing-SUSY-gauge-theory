import ActualFreeRadialScaling432
import ActualFreeRadialResidues432
import ActualRadialCutoffLite432

/-! Literal one-letter spinor flux angular/radial integral from
the actual old spinor covariance and the explicit smoothTransition
test. The coefficient is exactly the qX source array. -/
namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set LinearJets.RadialGaussian
open ActualRadialIntegralLite432
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

/-- Actual normalized old spinor kernel in physical radial coordinates. -/
theorem spinor_radial (x : GoT.E4) (hx : x≠0) (a b : Fin 4) :
    spinorKernel a b (oldCoords x)=
      (-κ/(‖x‖:ℂ)^3)*(slash (normal x)*(-chargeSpin)) a b := by
  unfold spinorKernel slash
  rw [oldCoords_normSq,oldCinv_eq_charge_inverse]
  simp only [Matrix.sum_mul,Finset.sum_apply,Matrix.smul_mul,Matrix.smul_apply,
    Matrix.mul_apply,smul_eq_mul,normal,oldCoords]
  simp [Fin.sum_univ_four]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)]
  ring

def literalRadialX (q β : Fin 4) (p : Fin 6) (x : GoT.E4) : ℂ :=
  ∑ μ : Fin 4,∑ a : Fin 4,
    baseRadialDerivative μ x *
    (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ) q a *
    spinorKernel a β (oldCoords x)

theorem literalRadialX_formula (q β : Fin 4) (p : Fin 6) (x : GoT.E4) (hx:x≠0) :
    literalRadialX q β p x =
      (-κ*(cutoffWeight fluxChi ‖x‖:ℂ))*
        (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*(-chargeSpin)) q β := by
  have hN := normal_unit hx
  unfold literalRadialX baseRadialDerivative
  simp_rw [spinor_radial x hx]
  have hsum :
    (∑ μ:Fin 4, (normal x μ) •
      (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*gammaSpin μ*
        (slash (normal x)*(-chargeSpin)))) =
      gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*(-chargeSpin) := by
    simp only [←mul_assoc,←Finset.sum_mul,mul_assoc]
    rw [←Finset.mul_sum,←Finset.mul_sum,←Finset.smul_sum]
    change gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*
       (slash (normal x)*(slash (normal x)*(-chargeSpin)))=_
    rw [←mul_assoc (slash _),slash_sq hN,one_mul]
  have he := congrArg (fun M:Dirac=>M q β) hsum
  simp [Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,smul_eq_mul,normal] at he
  unfold cutoffWeight
  push_cast
  -- Collect the common radial factor χ'/r³ before the exact
  -- angular Clifford sum, with no numerical sphere approximation.
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)]
  linear_combination (-κ*(deriv fluxChi ‖x‖:ℂ))*he

theorem literalRadialX_integral (q β : Fin 4) (p : Fin 6) :
    (∫ x:GoT.E4,literalRadialX q β p x)=qX q β p := by
  calc
    _ = ∫ x:GoT.E4, (-κ*(cutoffWeight fluxChi ‖x‖:ℂ))*
        (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*(-chargeSpin)) q β := by
      apply integral_congr_ae
      filter_upwards [ae_ne (0:GoT.E4)] with x hx
      exact literalRadialX_formula q β p x hx
    _ = 2*(Real.pi:ℂ)^2*κ*
        (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)*(-chargeSpin)) q β := by
      simp_rw [←mul_assoc,mul_comm (-κ),mul_assoc]
      rw [integral_mul_const,integral_mul_const,←integral_complex_ofReal,concrete_cutoff_flux_total]
      push_cast
      ring
    _ = _ := radialX_eq_qX q β p

end
end ChargeCalibration

#print axioms ChargeCalibration.literalRadialX_formula
#print axioms ChargeCalibration.literalRadialX_integral
