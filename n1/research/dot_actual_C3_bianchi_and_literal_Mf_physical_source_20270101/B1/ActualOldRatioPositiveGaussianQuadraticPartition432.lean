import ActualLemma11UsedMarginalExtraction432

/-! Actual centered positive Gaussian tilt on the SAME
original precision. Multiplying by exp(t sum z_i^2) is exactly
a partition ratio for Q−2tI; the original physical observer
is not re-sampled at that precision. The identity is used
only to estimate a positive moment. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]

theorem actualOldRatioQuadraticShift432(Q:Matrix I I ℝ)(t:ℝ)(z:I→ℝ):
    originalRealQuadratic944 (Q-(2*t)•(1:Matrix I I ℝ)) z=
      originalRealQuadratic944 Q z-2*t*(∑i:I,(z i)^2):=by
  unfold originalRealQuadratic944
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_sub,dotProduct_smul]
  congr 1
  unfold dotProduct
  simp only [pow_two]
  ring

theorem actualOldRatioPositiveGaussianQuadraticMomentPartition432
    (Q:Matrix I I ℝ)(t:ℝ):
    (∫z:I→ℝ,(Real.exp(t*(∑i:I,(z i)^2)):ℂ)*actualComplexDensity Q 1 z)=
      originalComplexPartition944 (Q-(2*t)•(1:Matrix I I ℝ)) 1/
        originalComplexPartition944 Q 1:=by
  unfold actualComplexDensity
  have h (z:I→ℝ):
      (Real.exp(t*(∑i:I,(z i)^2)):ℂ)*
        (Complex.exp (-(1:ℂ)*(originalRealQuadratic944 Q z:ℂ)/2)/
          originalComplexPartition944 Q 1)=
      Complex.exp (-(1:ℂ)*(originalRealQuadratic944 (Q-(2*t)•(1:Matrix I I ℝ)) z:ℂ)/2)/
          originalComplexPartition944 Q 1:=by
    rw [←Complex.ofReal_exp,mul_div_assoc,←Complex.exp_add]
    rw [actualOldRatioQuadraticShift432]
    push_cast
    congr 2
    ring
  simp_rw [h]
  rw [integral_div]
  rfl

/-- The two partitions are the original exact Gaussian
normalizers. Shift positivity is the true spectral
quadratic reserve, not a new physical covariance. -/
theorem actualOldRatioPositiveGaussianQuadraticMomentExact432
    (Q:Matrix I I ℝ)(t:ℝ)(hQ:Q.PosDef)
    (hQt:(Q-(2*t)•(1:Matrix I I ℝ)).PosDef):
    (∫z:I→ℝ,(Real.exp(t*(∑i:I,(z i)^2)):ℂ)*actualComplexDensity Q 1 z)=
      (Real.sqrt Q.det/Real.sqrt (Q-(2*t)•(1:Matrix I I ℝ)).det:ℝ):=by
  rw [actualOldRatioPositiveGaussianQuadraticMomentPartition432,
    actualComplexPartitionExact _ hQt 1 (by norm_num),
    actualComplexPartitionExact _ hQ 1 (by norm_num)]
  have hq:(Real.sqrt Q.det:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hQ.det_pos).ne'
  have ht:(Real.sqrt (Q-(2*t)•(1:Matrix I I ℝ)).det:ℂ)≠0:=by
    exact_mod_cast (Real.sqrt_pos.2 hQt.det_pos).ne'
  have hp:(((Real.pi:ℂ)/(1/2))^(1/2:ℂ))^(Fintype.card I)≠0:=by positivity
  push_cast
  field_simp [hq,ht,hp]

end
end Step17Source.Occupied.Marked
