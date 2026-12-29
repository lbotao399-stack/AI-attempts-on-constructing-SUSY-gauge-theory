import XuGap.OriginalShortRelativeWeight851
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
/-- Same literal scalar normalization: no volume factor or separate
probability for the marked sample. -/
theorem originalShortRelativeRatio851 (d ε0 εF:ℝ)(A B:E)
    (hd:|d-1|≤ε0)(h0:ε0≤1/2)(hF:‖A-B‖≤εF):
    ‖d⁻¹ • A-B‖≤2*(εF+ε0*‖B‖):=by
  have hlow:1/2≤d:=by
    have h:=neg_le_of_abs_le hd
    linarith
  have hp:0<d:=by linarith
  have hInv:d⁻¹≤2:=by
    rw [←one_div]
    exact (div_le_iff₀ hp).2 (by linarith)
  have hAB:‖A-d•B‖≤εF+ε0*‖B‖:=by
    rw [show A-d•B=(A-B)+(1-d)•B by rw [sub_smul,one_smul];abel]
    calc
      _≤‖A-B‖+‖(1-d)•B‖:=norm_add_le _ _
      _≤_:=by
        rw [norm_smul,Real.norm_eq_abs,abs_sub_comm]
        exact add_le_add hF (mul_le_mul_of_nonneg_right hd (norm_nonneg B))
  have he:d⁻¹•A-B=d⁻¹•(A-d•B):=by
    rw [smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le)]
  calc
    _≤2*‖A-d•B‖:=mul_le_mul_of_nonneg_right hInv (norm_nonneg _)
    _≤_:=mul_le_mul_of_nonneg_left hAB (by norm_num)
variable {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
/-- The two integrated absolute deficits are computed on ONE actual
normalized Gaussian. The perturbed denominator is its own same
weight integral, and never an independently fitted vacuum scalar. -/
theorem originalShortRelativeIntegralRatio851 (w:Ω→ℝ)(f:Ω→E)
    [CompleteSpace E](hw:Integrable w μ)(hf:Integrable f μ)
    (hwf:Integrable (fun x=>w x•f x) μ)(ε0 εF:ℝ)
    (h0:ε0≤1/2)
    (hW:(∫ x,|w x-1| ∂μ)≤ε0)
    (hF:(∫ x,‖w x•f x-f x‖ ∂μ)≤εF):
    ‖(∫ x,w x ∂μ)⁻¹•(∫ x,w x•f x ∂μ)-(∫ x,f x ∂μ)‖≤
       2*(εF+ε0*‖∫ x,f x ∂μ‖):=by
  refine originalShortRelativeRatio851 _ ε0 εF _ _ ?_ h0 ?_
  · have hc:Integrable (fun _ : Ω => (1:ℝ)) μ:=integrable_const _
    have hh:=norm_integral_le_integral_norm (μ:=μ) (fun x=>w x-1)
    rw [integral_sub hw hc] at hh
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,Real.norm_eq_abs] at hh
    exact hh.trans hW
  · have hh:=norm_integral_le_integral_norm (μ:=μ) (fun x=>w x•f x-f x)
    rw [integral_sub hwf hf] at hh
    exact hh.trans hF
#print axioms originalShortRelativeRatio851
#print axioms originalShortRelativeIntegralRatio851
end
end XuGap.NativeSchwartz
