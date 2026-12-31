import ActualOldLaterNextOutputBasisIntegratedEnvelope432
import XuGap.OriginalMarkedComplexGaussian944
import XuGap.OriginalMarkedComplexReindex944

/-! Exact original USED density/whole conditional observer change
for the actual signed physical read coordinate action. Precision
is the true restricted window inverse. A signed gauge coordinate
change at fixed genuine chart is orthogonal; its determinant
absolute value one preserves the whole normalized complex phase.
This is neither a new covariance nor a per-role Gaussian. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {J:Type}[Fintype J][DecidableEq J]

theorem actualOldUsedOrthogonalDet432(O:Matrix J J ℝ)
    (hO:O.transpose*O=1):|O.det|=1:=by
  have h:=congrArg Matrix.det hO
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at h
  rcases mul_self_eq_one_iff.mp h with h|h <;> simp [h]

theorem actualOldUsedOrthogonalPartition432(Q Q':Matrix J J ℝ)
    (O:Matrix J J ℝ)(hO:O.transpose*O=1)
    (hQ:O.transpose*Q'*O=Q)(β:ℂ):
    originalComplexPartition944 Q' β=originalComplexPartition944 Q β:=by
  have hd:=actualOldUsedOrthogonalDet432 O hO
  have hn:O.det≠0:=by intro h; simp [h] at hd
  let f:=fun x:J→ℝ=>Complex.exp (-β*(originalRealQuadratic944 Q' x:ℂ)/2)
  have hf:StronglyMeasurable f:=by
    exact ((Complex.continuous_exp.measurable).comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (originalRealQuadraticMeas944 Q'))).div_const _)).stronglyMeasurable
  have he:∀x,f (O.toLin' x)=Complex.exp (-β*(originalRealQuadratic944 Q x:ℂ)/2):=by
    intro x
    unfold f
    rw [originalRealQuadraticCongr944]
    have hs:star O=O.transpose:=by ext i j;simp [Matrix.star_apply]
    rw [hs,hQ]
  have hi:=originalCommonComplexChange944 O hn f hf
  simp_rw [he] at hi
  have hd':|O.det⁻¹|=1:=by rw [abs_inv,hd,inv_one]
  rw [hd',one_smul] at hi
  exact hi.symm

theorem actualOldUsedOrthogonalDensity432(Q Q':Matrix J J ℝ)
    (O:Matrix J J ℝ)(hO:O.transpose*O=1)
    (hQ:O.transpose*Q'*O=Q)(β:ℂ)(z:J→ℝ):
    actualComplexDensity Q' β (O.toLin' z)=actualComplexDensity Q β z:=by
  unfold actualComplexDensity
  rw [actualOldUsedOrthogonalPartition432 Q Q' O hO hQ β,originalRealQuadraticCongr944]
  have hs:star O=O.transpose:=by ext i j;simp [Matrix.star_apply]
  rw [hs,hQ]

/-- Same whole selected observer including one Weight. The
physical complete map/label equality is a named receipt at
the actual transported argument, not just matched supports.
Any signed/anti-linear output action can be taken AFTER this
same integral on its finite coefficient rows. -/
theorem actualOldUsedOrthogonalWholeIntegral432(Q Q':Matrix J J ℝ)
    (O:Matrix J J ℝ)(hO:O.transpose*O=1)
    (hQ:O.transpose*Q'*O=Q)(β:ℂ)
    (F G F' G':(J→ℝ)→ℂ)
    (hv:∀z,F' (O.toLin' z)*G' (O.toLin' z)=F z*G z)
    (hMeas:StronglyMeasurable (fun z=>F' z*G' z*actualComplexDensity Q' β z)):
    (∫z,F' z*G' z*actualComplexDensity Q' β z)=
      ∫z,F z*G z*actualComplexDensity Q β z:=by
  have hd:=actualOldUsedOrthogonalDet432 O hO
  have hn:O.det≠0:=by intro h; simp [h] at hd
  have hd':|O.det⁻¹|=1:=by rw [abs_inv,hd,inv_one]
  have hi:=originalCommonComplexChange944 O hn
    (fun z=>F' z*G' z*actualComplexDensity Q' β z) hMeas
  simp_rw [hv,actualOldUsedOrthogonalDensity432 Q Q' O hO hQ β,hd',one_smul] at hi
  exact hi.symm

/-- Literal distinct Used coordinate type relabelling (the
true support map must supply e); same partition phase and zero
branch, not a fresh covariance. -/
theorem actualOldUsedCoordinateReindexDensity432 {K:Type}
    [Fintype K][DecidableEq K](Q:Matrix J J ℝ)(e:K≃J)
    (β:ℂ)(z:K→ℝ):
    actualComplexDensity (Q.submatrix e e) β z=
      actualComplexDensity Q β (z∘e.symm):=by
  unfold actualComplexDensity
  rw [originalQuadraticReindex944 Q e z,originalPartitionReindex944 Q e β]

variable {I G RR:Type}[Fintype I][DecidableEq I][DecidableEq G][Fintype RR]
variable (w w':Windows I G)(A A':Rows G RR)(U:Finset I)

/-- Actual original USED precision after orthogonally
transporting the literal USED window covariance. The only
physical input here is that exact actual covariance read
congruence, not a new arbitrary Q; nonsingular inverse
identities supplied by original true positive windows. -/
theorem actualOldHeldUsedPrecisionOrthogonal432
    (y:ℝ)(O:Matrix U U ℝ)
    (hO:O.transpose*O=1)(hO':O*O.transpose=1)
    (hCov:(actualUsedCoordinateWindow w' U).cov A'=
      O*((actualUsedCoordinateWindow w U).cov A)*O.transpose)
    (hI:((actualUsedCoordinateWindow w U).cov A)*
      ((actualUsedCoordinateWindow w U).cov A)⁻¹=1):
    O.transpose*actualHeldLocalPrecision w' A' U y*O=
      actualHeldLocalPrecision w A U y:=by
  unfold actualHeldLocalPrecision
  let C:Matrix U U ℝ:=(actualUsedCoordinateWindow w U).cov A
  let C':Matrix U U ℝ:=(actualUsedCoordinateWindow w' U).cov A'
  change O.transpose*(y⁻¹ • C'⁻¹)*O=y⁻¹ • C⁻¹
  have hS:C'*(O*C⁻¹*O.transpose)=1:=by
    rw [hCov]
    simp [Matrix.mul_assoc,←Matrix.mul_assoc O.transpose O,hO,hI,hO']
  have hInv:C'⁻¹=O*C⁻¹*O.transpose:=Matrix.inv_eq_right_inv hS
  rw [hInv]
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  calc
    O.transpose*(O*C⁻¹*O.transpose)*O=(O.transpose*O)*C⁻¹*(O.transpose*O):=by simp [Matrix.mul_assoc]
    _=C⁻¹:=by rw [hO,Matrix.one_mul,Matrix.mul_one]

/-- Actual same one Used source integral; source coefficient and
scalar weight are not separately resampled. In distinct chart
index types first use the literal physical Used reindex equiv
and existing originalQuadraticReindex944/partition theorem. -/
theorem actualOldHeldUsedOrthogonalIntegral432
    (y:ℝ)(β:ℂ)(O:Matrix U U ℝ)
    (hO:O.transpose*O=1)(hO':O*O.transpose=1)
    (hCov:(actualUsedCoordinateWindow w' U).cov A'=
      O*((actualUsedCoordinateWindow w U).cov A)*O.transpose)
    (hI:((actualUsedCoordinateWindow w U).cov A)*
      ((actualUsedCoordinateWindow w U).cov A)⁻¹=1)
    (F G F' G':(U→ℝ)→ℂ)
    (hv:∀z,F' (O.toLin' z)*G' (O.toLin' z)=F z*G z)
    (hMeas:StronglyMeasurable (fun z=>F' z*G' z*
      actualComplexDensity (actualHeldLocalPrecision w' A' U y) β z)):
    actualOldNextUsedBasisIntegral432 w' A' U y β G' F'=
      actualOldNextUsedBasisIntegral432 w A U y β G F:=
  actualOldUsedOrthogonalWholeIntegral432 _ _ O hO
    (actualOldHeldUsedPrecisionOrthogonal432 w w' A A' U y O hO hO' hCov hI)
    β F G F' G' hv hMeas

end
end Step17Source.Occupied.Marked