import ActualOldRatioPositiveGaussianQuadraticPartition432
import ActualOldCompleteUsedGaussianDensity432

/-! Actual complex normalized density absolute comparison on
the SAME positive original precision, using exact physical
partition normalization. The scalar abs law is only a bound,
not a replacement of the signed complex coefficient integral.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap MeasureTheory Matrix
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable (Q:Matrix I I ℝ)(β:ℂ)(hQ:Q.PosDef)(hβ:0<β.re)
variable (z:I→ℝ)

theorem actualOldRatioComplexDensityAbsFactor432:
    ‖actualComplexDensity Q β z‖=
      (‖originalComplexPartition944 Q (β.re:ℂ)‖/
        ‖originalComplexPartition944 Q β‖)*
      ‖actualComplexDensity Q (β.re:ℂ) z‖:=by
  have hr:0<((β.re:ℂ)).re:=by simpa
  have hp:‖originalComplexPartition944 Q (β.re:ℂ)‖≠0:=by
    rw [norm_ne_zero_iff,actualComplexPartitionExact Q hQ _ hr]
    have hs:(Real.sqrt Q.det:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hQ.det_pos).ne'
    have hb:(β.re:ℂ)≠0:=by exact_mod_cast hβ.ne'
    positivity
  have hpβ:‖originalComplexPartition944 Q β‖≠0:=by
    rw [norm_ne_zero_iff,actualComplexPartitionExact Q hQ β hβ]
    have hs:(Real.sqrt Q.det:ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hQ.det_pos).ne'
    have hb:β≠0:=by intro hz;rw [hz,Complex.zero_re] at hβ;linarith
    positivity
  unfold actualComplexDensity
  rw [norm_div,norm_div,Complex.norm_exp,Complex.norm_exp]
  have he:(-β*(originalRealQuadratic944 Q z:ℂ)/2).re=
      (-(β.re:ℂ)*(originalRealQuadratic944 Q z:ℂ)/2).re:=by
    simp [Complex.mul_re,Complex.div_re]
  rw [he]
  field_simp [hp,hpβ]

/-- Exact same physical β/y scaling of the positive comparison
density to its one real Gaussian precision, including correct
partition normalization; no unrelated Gaussian is introduced. -/
theorem actualOldRatioComplexDensityRealPrecision432(y:ℝ):
    actualComplexDensity (y⁻¹•Q) (β.re:ℂ) z=
      actualComplexDensity ((β.re*y⁻¹)•Q) 1 z:=by
  rw [actualOldDensityScale432,actualOldDensityScale432]
  congr 1
  push_cast
  ring

end
end Step17Source.Occupied.Marked
