import ActualFirstStationaryConnectorTangent432
import ActualFirstProtectedPredictorReadAgreement432

/-! Flat normalized connector Lie read has same first derivative
as actual unnormalized mean. Normalization differentiates only its
scalar; colorCoeff(I)=0. Same measured Q0=1 gives Q†=1 at base.
No second-order identity or arbitrary nonflat normalization claim. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix

theorem actualFirstLieReadIdentityZero432 (c:Fin 3):
    colorCoeff (1:Mat2) c=0:=by
  fin_cases c <;> simp [colorCoeff,traceReal, colorBasis,
    Matrix.trace,Fin.sum_univ_two]

/-- Original normalized matrix radial scalar factor is smooth at
the actual mean identity; regardless of scalar derivative, the
actual Lie read is unchanged there. -/
theorem actualFirstFlatNormalizedLieRead432
    (M:ℝ→Mat2)(r:ℝ→ℝ)(c:Fin 3)(v s:ℝ)
    (hM:M 0=1)(hr:r 0=1)
    (hD:HasDerivAt (fun t=>colorCoeff (M t) c) v 0)
    (hR:HasDerivAt r s 0):
    HasDerivAt (fun t=>colorCoeff ((r t:ℂ) • M t) c) v 0:=by
  have h:=hR.mul hD
  have hz:colorCoeff (M 0) c=0:=by rw [hM,actualFirstLieReadIdentityZero432]
  convert h using 1
  · funext t
    rw [colorCoeff_smul]
  · rw [hr,hz]
    ring

theorem actualFirstFlatNormalizedLieGerm432
    (M:ℝ→Mat2)(c:Fin 3)(v s:ℝ)
    (hM:M 0=1)
    (hD:HasDerivAt (fun t=>colorCoeff (M t) c) v 0)
    (hR:HasDerivAt
      (fun t=>(Real.sqrt ((Matrix.trace (star (M t)*M t)).re/2))⁻¹) s 0):
    HasDerivAt (fun t=>colorCoeff (actualFirstProtectedNormalizedMean432 (M t)) c) v 0:=by
  let r:=fun t=>(Real.sqrt ((Matrix.trace (star (M t)*M t)).re/2))⁻¹
  have hr:r 0=1:=by simp [r,hM,Matrix.trace,Fin.sum_univ_two]
  convert actualFirstFlatNormalizedLieRead432 M r c v s hM hr hD hR using 1
  funext t
  unfold actualFirstProtectedNormalizedMean432 r
  push_cast
  rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstFlatNormalizedLieGerm432
