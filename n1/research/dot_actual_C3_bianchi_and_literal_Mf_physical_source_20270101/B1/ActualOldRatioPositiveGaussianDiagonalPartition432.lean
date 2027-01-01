import ActualOldRatioPositiveGaussianQuadraticPartition432

/-! True original centered positive Gaussian partition price
for an actual nonnegative diagonal endpoint tilt. The shifted
precision is used only for this numerical moment estimate;
no altered signed physical law. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]

theorem actualOldRatioDiagonalQuadraticShift432
    (Q:Matrix I I ℝ)(d:I→ℝ)(p:ℝ)(z:I→ℝ):
    originalRealQuadratic944 (Q-(2*p)•Matrix.diagonal d) z=
      originalRealQuadratic944 Q z-2*p*(∑i:I,d i*(z i)^2):=by
  unfold originalRealQuadratic944
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul]
  congr 1
  unfold dotProduct
  simp only [Matrix.diagonal_mulVec,Pi.mul_apply,pow_two]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualOldRatioPositiveGaussianDiagonalPartition432
    (Q:Matrix I I ℝ)(d:I→ℝ)(p:ℝ):
    (∫z:I→ℝ,(Real.exp(p*(∑i:I,d i*(z i)^2)):ℂ)*actualComplexDensity Q 1 z)=
      originalComplexPartition944 (Q-(2*p)•Matrix.diagonal d) 1/
        originalComplexPartition944 Q 1:=by
  unfold actualComplexDensity
  have h (z:I→ℝ):
      (Real.exp(p*(∑i:I,d i*(z i)^2)):ℂ)*
        (Complex.exp (-(1:ℂ)*(originalRealQuadratic944 Q z:ℂ)/2)/
          originalComplexPartition944 Q 1)=
      Complex.exp (-(1:ℂ)*(originalRealQuadratic944 (Q-(2*p)•Matrix.diagonal d) z:ℂ)/2)/
          originalComplexPartition944 Q 1:=by
    rw [←Complex.ofReal_exp,mul_div_assoc,←Complex.exp_add,
      actualOldRatioDiagonalQuadraticShift432]
    push_cast
    congr 2
    ring
  simp_rw [h]
  rw [integral_div]
  rfl

theorem actualOldRatioPositiveGaussianDiagonalPartitionExact432
    (Q:Matrix I I ℝ)(d:I→ℝ)(p:ℝ)(hQ:Q.PosDef)
    (hQt:(Q-(2*p)•Matrix.diagonal d).PosDef):
    (∫z:I→ℝ,(Real.exp(p*(∑i:I,d i*(z i)^2)):ℂ)*actualComplexDensity Q 1 z)=
      (Real.sqrt Q.det/Real.sqrt (Q-(2*p)•Matrix.diagonal d).det:ℝ):=by
  rw [actualOldRatioPositiveGaussianDiagonalPartition432,
    actualComplexPartitionExact _ hQt 1 (by norm_num),
    actualComplexPartitionExact _ hQ 1 (by norm_num)]
  have hq:(Real.sqrt Q.det:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hQ.det_pos).ne'
  have ht:(Real.sqrt (Q-(2*p)•Matrix.diagonal d).det:ℂ)≠0:=by
    exact_mod_cast (Real.sqrt_pos.2 hQt.det_pos).ne'
  have hp:(((Real.pi:ℂ)/(1/2))^(1/2:ℂ))^(Fintype.card I)≠0:=by positivity
  push_cast
  field_simp [hq,ht,hp]

end
end Step17Source.Occupied.Marked
