import ActualOldNativeGaussianIntegralNormalize432
import OriginalMarkedComplexGaussian944
/-! Exact signed original complex Gaussian ratio transfer. The
partition phase is RETAINED through its actual normalizer, unlike
absolute comparison. Both integrals are on the same coordinates and
same original positive precision Q. No fitted density or h0. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory Filter
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeComplexSignedRatioIntegral432(Q:Matrix I I ℝ)(hQ:Q.PosDef)(b β:ℂ)(hb:0<b.re)
    (d:(I→ℝ)→ℝ)(f:(I→ℝ)→ℂ):
    let q:=originalRealQuadratic944 Q
    (originalGaussianPartition944 Q:ℂ)*
      (∫z,Complex.exp ((q z:ℂ)/2-β*(d z:ℂ))*f z ∂originalGaussianMeasure944 Q)=
    originalComplexPartition944 Q b*
      (∫z,Complex.exp (-β*(d z:ℂ)+b*(q z:ℂ)/2)*f z*
       (Complex.exp (-b*(q z:ℂ)/2)/originalComplexPartition944 Q b)):=by
  intro q
  let F:=fun z:I→ℝ=>Complex.exp ((q z:ℂ)/2-β*(d z:ℂ))*f z
  have hL:=actualOldNativeGaussianIntegralNormalize432 Q hQ F
  have he(z:I→ℝ):Real.exp (-q z/2) • F z=Complex.exp (-β*(d z:ℂ))*f z:=by
    unfold F
    rw [Complex.real_smul,Complex.ofReal_exp,←mul_assoc,←Complex.exp_add]
    push_cast
    congr 2
    ring
  change (∫z,Real.exp (-q z/2) • F z)=originalGaussianPartition944 Q • ∫z,F z ∂originalGaussianMeasure944 Q at hL
  simp_rw [he] at hL
  rw [Complex.real_smul] at hL
  have hZ:originalComplexPartition944 Q b≠0:=norm_pos_iff.mp (originalComplexPartitionCompare944 Q hQ b hb).1
  calc
    _=∫z,Complex.exp (-β*(d z:ℂ))*f z:=hL.symm
    _=_:=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z=>by
        have hx:Complex.exp (-β*(d z:ℂ)+b*(q z:ℂ)/2)*Complex.exp (-b*(q z:ℂ)/2)=Complex.exp (-β*(d z:ℂ)):=by
          rw [←Complex.exp_add]
          congr 1
          ring
        dsimp only
        rw [←hx]
        field_simp [hZ]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeComplexSignedRatioIntegral432
