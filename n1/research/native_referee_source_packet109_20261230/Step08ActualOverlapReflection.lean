import Step08ActualWilsonReflection
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- Real sign functional calculus is odd on the finite Hermitian spectrum;
there is no eigenmode normality shortcut and zero eigenvalue is harmless. -/
theorem finite_hermitian_sign_neg (A : FieldOp N) (hA : IsSelfAdjoint A) :
    cfc Real.sign (-A)= -cfc Real.sign A := by
  have hcont : ContinuousOn Real.sign ((-·) '' spectrum ℝ A) :=
    (A.finite_real_spectrum.image (fun x : ℝ => -x)).continuousOn _
  calc
    _ = cfc (fun x : ℝ => Real.sign (-x)) A := (cfc_comp_neg Real.sign A hcont hA).symm
    _ = _ := by simp only [Real.sign_neg,cfc_neg]

/-- Exact finite author's literal overlap is covariant under the linear
AP-cut-preserving spatial reflection, not OS conjugation. -/
theorem actualOverlap_reflection (cut : Lattice N) (μ : Fin 4) (U : GaugeField N)
    (hU : Regular U) :
    actualLinearReflection cut μ (overlap cut U) = overlap cut (reflectGauge cut μ U) := by
  let F := actualLinearReflection cut μ
  let A := hermitianWilson cut U
  let B := hermitianWilson cut (reflectGauge cut μ U)
  have hA : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut U hU).1
  have hFa : IsSelfAdjoint (F A) := by
    rw [isSelfAdjoint_iff,← map_star,hA.star_eq]
  have hAB : F A = -B := actualHermitianWilson_reflection cut μ U
  have hB : IsSelfAdjoint B := by
    have hc := hFa
    rw [hAB,isSelfAdjoint_iff,star_neg,neg_inj] at hc
    exact hc
  have hcontinuous : Continuous F := F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hsign : F (cfc Real.sign A)=cfc Real.sign (F A) :=
    F.toStarAlgHom.map_cfc Real.sign A (A.finite_real_spectrum.continuousOn _) hcontinuous hA hFa
  change F ((1/2:ℝ) • (1+onSpin gammaFive*cfc Real.sign A)) =
    (1/2:ℝ) • (1+onSpin gammaFive*cfc Real.sign B)
  rw [map_smul,map_add,map_one,map_mul,show F (onSpin gammaFive)= -onSpin gammaFive from actualLinearReflection_grading cut μ,
    hsign,hAB,finite_hermitian_sign_neg B hB,neg_mul_neg]

#print axioms finite_hermitian_sign_neg
#print axioms actualOverlap_reflection
end
end Paper
