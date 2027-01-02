import OriginalActualFullIncidentNativeCombined432
namespace XuGap
open Matrix MeasureTheory
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeJoinedDensityMeas432(Q:Matrix I I ℝ)(β:ℂ):
    Measurable (MagneticGrid.originalJoinedDensity944 Q β):=by
  unfold MagneticGrid.originalJoinedDensity944
  have h:=originalRealQuadraticMeas944 Q
  fun_prop
theorem actualOldNativeJoinedDensityIntegrable432(Q:Matrix I I ℝ)(hQ:Q.PosDef)(β:ℂ)(hβ:0<β.re):
    Integrable (MagneticGrid.originalJoinedDensity944 Q β):=by
  have hi:Integrable (fun z:I→ℝ=>Complex.exp (-β*(originalRealQuadratic944 Q z:ℂ)/2)):=by
    by_contra h
    have h0:=integral_undef h
    have hp:= (originalComplexPartitionCompare944 Q hQ β hβ).1
    unfold originalComplexPartition944 at hp
    rw [h0,norm_zero] at hp
    exact (lt_irrefl _ hp)
  exact hi.div_const _
theorem actualOldNativeJoinedDensityReal432(Q:Matrix I I ℝ)(hQ:Q.PosDef)(b:ℝ)(hb:0<b)(z:I→ℝ):
    MagneticGrid.originalJoinedDensity944 Q (b:ℂ) z =
      ((Real.exp (-originalRealQuadratic944 (b•Q) z/2)/originalGaussianPartition944 (b•Q):ℝ):ℂ):=by
  have hq (v:I→ℝ):originalRealQuadratic944 (b•Q) v=b*originalRealQuadratic944 Q v:=by
    simp [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]
  have he (v:I→ℝ):Complex.exp (-(b:ℂ)*(originalRealQuadratic944 Q v:ℂ)/2)=
      (Real.exp (-originalRealQuadratic944 (b•Q) v/2):ℂ):=by
    rw [hq,Complex.ofReal_exp]
    push_cast
    ring_nf
  have hz:originalComplexPartition944 Q (b:ℂ)=(originalGaussianPartition944 (b•Q):ℂ):=by
    unfold originalComplexPartition944 originalGaussianPartition944
    simp_rw [he]
    exact integral_complex_ofReal
  unfold MagneticGrid.originalJoinedDensity944
  rw [he,hz,Complex.ofReal_div]
theorem actualOldNativeJoinedDensityNormRatio432(Q:Matrix I I ℝ)(hQ:Q.PosDef)(β:ℂ)(hβ:0<β.re)(z:I→ℝ):
    ‖MagneticGrid.originalJoinedDensity944 Q β z‖ =
      (‖β‖/β.re)^((Fintype.card I:ℝ)/2)*‖MagneticGrid.originalJoinedDensity944 Q (β.re:ℂ) z‖:=by
  rw [MagneticGrid.originalJoinedDensity944,originalComplexDensityMagnitude944 Q hQ β hβ,
    actualOldNativeJoinedDensityReal432 Q hQ β.re hβ z,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.exp_pos _).le
      (originalGaussianPartitionPositive944 _ (hQ.smul hβ)).le)]
end
end XuGap
#print axioms XuGap.actualOldNativeJoinedDensityMeas432
#print axioms XuGap.actualOldNativeJoinedDensityIntegrable432
#print axioms XuGap.actualOldNativeJoinedDensityReal432
#print axioms XuGap.actualOldNativeJoinedDensityNormRatio432
