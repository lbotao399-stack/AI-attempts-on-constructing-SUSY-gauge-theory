import ActualFreeRadialXFlux432

/-! Literal one-letter curvature local flux: exact curvature
contraction, vanishing angular constant, actual first-Taylor
angular second moment, and the normalized qF coefficient. -/
namespace ChargeCalibration
open GoT LatticeGap MeasureTheory Set LinearJets.RadialGaussian
open ActualRadialIntegralLite432 ActualRadialAngularLite432
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
noncomputable section

theorem curvature_gamma_mirror (x : GoT.E4) (hx : x≠0) (a b : Fin 4) :
    (∑ p:Fin 6,
      curvatureKernel (planeFirst p) (planeSecond p) a b (oldCoords x) •
      (gammaSpin (planeFirst p)*gammaSpin (planeSecond p)))=
      (κ/(‖x‖:ℂ)^4) •
       ((2:ℂ) • commD (gammaSpin a) (gammaSpin b)-
        (4:ℂ) • ((normal x a) • commD (slash (normal x)) (gammaSpin b)-
                 (normal x b) • commD (slash (normal x)) (gammaSpin a))) := by
  have ho : oldCoords x≠0 := fun e=>hx (oldCoords_injective (by simpa using e))
  simp_rw [curvature_mirror _ ho,oldRadius_physical,oldNormal_physical]
  -- The two reflection products are antisymmetric under p swap.
  -- The increasing six planes give the full Clifford commutator
  -- of the two mirror families, with the exact factor 1/2.
  have h : (∑ p:Fin 6,
      (mirror (normal x) (planeFirst p) a*mirror (normal x) (planeSecond p) b-
       mirror (normal x) (planeFirst p) b*mirror (normal x) (planeSecond p) a) •
        (gammaSpin (planeFirst p)*gammaSpin (planeSecond p))) =
      (1/2:ℂ) • commD (mix (normal x) gammaSpin a) (mix (normal x) gammaSpin b) := by
    ext i j
    simp [commD,mix,mirror,planeFirst,planeSecond,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.mul_apply,Fin.sum_univ_succ,smul_eq_mul,gammaSpin,Complex.I_sq]
    ring
  simp only [mul_smul,←Finset.smul_sum,h,mix_gamma,reflected,commD,smul_sub,smul_smul,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul]
  match_scalars <;> ring

def literalRadialF (p:Fin 6) (x:GoT.E4) : Dirac :=
  ∑ μ:Fin 4,∑ t:Fin 6,
    (baseRadialDerivative μ x *
      curvatureKernel (planeFirst t) (planeSecond t) (planeFirst p) (planeSecond p)
        (oldCoords x)) •
        (gammaSpin (planeFirst t)*gammaSpin (planeSecond t)*gammaSpin μ)

theorem literalRadialF_formula (p:Fin 6) (x:GoT.E4) (hx:x≠0) :
    literalRadialF p x =
      ((κ/(‖x‖:ℂ)^4)*(deriv fluxChi ‖x‖:ℂ)) •
        radialFmatrix (normal x) (planeFirst p) (planeSecond p) := by
  unfold literalRadialF baseRadialDerivative
  simp only [←smul_mul_assoc,Finset.sum_mul,mul_smul,←Finset.smul_sum]
  simp_rw [curvature_gamma_mirror x hx]
  unfold radialFmatrix slash
  simp only [normal,Complex.ofReal_mul,smul_smul,←Finset.smul_sum,
    Finset.mul_sum,Matrix.mul_smul]
  match_scalars <;> ring

/-- Angular sign of the constant term: n↦−n flips the single
radial derivative but leaves the curvature covariance even.
This is an actual odd integrand on physical volume. -/
theorem literalRadialF_constant_zero (p:Fin 6) (i j:Fin 4) :
    (∫ x:GoT.E4,literalRadialF p x i j)=0 := by
  let K := fun x:GoT.E4=>literalRadialF p x i j
  have he : ∀ᵐ x:GoT.E4,K (-x)= -K x := by
    filter_upwards [ae_ne (0:GoT.E4)] with x hx
    unfold K
    rw [literalRadialF_formula p x hx,literalRadialF_formula p (-x) (neg_ne_zero.mpr hx)]
    simp only [norm_neg]
    have hN : normal (-x)= -(normal x) := by
      funext μ
      simp [normal]
    rw [hN]
    simp [radialFmatrix,slash,commD,Finset.sum_neg_distrib,Matrix.mul_neg,Matrix.neg_mul,
      smul_neg,neg_smul,Matrix.neg_apply]
    ring
  have hneg : (∫ x:GoT.E4,K (-x))=∫ x:GoT.E4,K x := by
    exact (measurePreserving_neg (volume:Measure GoT.E4)).integral_comp
      (MeasurableEquiv.neg GoT.E4).measurableEmbedding K
  have h := integral_congr_ae he
  rw [integral_neg,hneg] at h
  change -(∫ x:GoT.E4,literalRadialF p x i j)=∫ x:GoT.E4,literalRadialF p x i j at h
  linear_combination (-1/2:ℂ)*h

/-- Exact actual angular second moment in the original cyclic
coordinate convention and physical complex scalar sense. -/
theorem oldAngular_second (μ ν:Fin 4) :
    (∫ x:GoT.E4,(cutoffWeight fluxChi ‖x‖:ℂ)*(normal x μ)*(normal x ν))=
      if μ=ν then -((Real.pi:ℂ)^2/2) else 0 := by
  rw [←integral_complex_ofReal]
  change ((angularMoment (cutoffWeight fluxChi) (μ+1) (ν+1):ℝ):ℂ)=_
  rw [actual_cutoff_second_moment fluxChi (fluxChi_smooth.of_le (by simp))
    (by norm_num) (by norm_num) fluxChi_deriv_support (fluxChi_one (by norm_num))
    (fluxChi_zero (by norm_num))]
  by_cases h:μ=ν <;> simp [h]

def literalRadialFTaylor (p:Fin 6) (dX:Fin 4→Dirac) (x:GoT.E4) : Dirac :=
  literalRadialF p x*(∑ ν:Fin 4,(x (ν+1):ℂ)•dX ν)

/-- Actual first-order angular Taylor integral. This is the
literal coefficient whose value was abstractly simplified by
radialFTaylor_normalized in the finite Clifford file. -/
theorem literalRadialFTaylor_integral (p:Fin 6) (dX:Fin 4→Dirac) (i j:Fin 4) :
    (∫ x:GoT.E4,literalRadialFTaylor p dX x i j)=
      radialFTaylor (planeFirst p) (planeSecond p) dX i j := by
  let a := planeFirst p
  let b := planeSecond p
  have hpoint (x:GoT.E4) (hx:x≠0) :
      literalRadialFTaylor p dX x =
       (κ*(cutoffWeight fluxChi ‖x‖:ℂ)) •
        (((2:ℂ) • (commD (gammaSpin a) (gammaSpin b)*slash (normal x))+
          (8:ℂ) • ((normal x a) • gammaSpin b-(normal x b) • gammaSpin a))*
         (∑ ν:Fin 4,(normal x ν) • dX ν)) := by
    unfold literalRadialFTaylor
    rw [literalRadialF_formula p x hx,radialFmatrix_reduced _ (normal_unit hx)]
    simp only [Matrix.smul_mul,smul_smul,Matrix.mul_sum,Matrix.mul_smul,
      cutoffWeight,normal]
    push_cast
    match_scalars <;> field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx)] <;> ring
  calc
    _ = ∫ x:GoT.E4,
       ((κ*(cutoffWeight fluxChi ‖x‖:ℂ)) •
        (((2:ℂ) • (commD (gammaSpin a) (gammaSpin b)*slash (normal x))+
          (8:ℂ) • ((normal x a) • gammaSpin b-(normal x b) • gammaSpin a))*
         (∑ ν:Fin 4,(normal x ν) • dX ν))) i j := by
      apply integral_congr_ae
      filter_upwards [ae_ne (0:GoT.E4)] with x hx
      exact congrArg (fun M:Dirac=>M i j) (hpoint x hx)
    _ = radialFTaylor a b dX i j := by
      -- Each angular quadratic term is integrable by the actual
      -- cutoff radial integrability and unit-coordinate bound.
      -- Expand finite matrix sums, integrate coefficientwise.
      simp only [radialFTaylor,slash,Matrix.sum_apply,Matrix.smul_apply,Matrix.mul_apply,
        Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
      simp_rw [←mul_assoc,integral_finset_sum,integral_add,integral_sub,integral_const_mul,
        integral_mul_const,oldAngular_second]
      simp [Fin.sum_univ_four]
      ring

end
end ChargeCalibration

#print axioms ChargeCalibration.curvature_gamma_mirror
#print axioms ChargeCalibration.oldAngular_second
#print axioms ChargeCalibration.literalRadialFTaylor_integral
