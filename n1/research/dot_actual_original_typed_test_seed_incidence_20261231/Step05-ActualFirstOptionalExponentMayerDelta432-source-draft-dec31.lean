import Step05ActualFirstTopDetSelectedScalarReentry432
import Mathlib.Tactic

/-! Exact original scalar Mayer difference, used with literal selected
protected top C3/C4 and determinant exponents. Same structural
eligibility and full physical key; no independently sampled factor. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo

theorem actualFirstOptionalExponentMayerDelta432 (A B:ℂ):
    ‖actualFirstOptionalExponentMayer432 A-actualFirstOptionalExponentMayer432 B‖≤
      ‖A-B‖*Real.exp (‖B‖+‖A-B‖):=by
  have he:actualFirstOptionalExponentMayer432 A-actualFirstOptionalExponentMayer432 B=
      Complex.exp (-B)*actualFirstOptionalExponentMayer432 (A-B):=by
    unfold actualFirstOptionalExponentMayer432
    rw [mul_sub,mul_one,←Complex.exp_add]
    congr 1 <;> ring
  rw [he,norm_mul]
  have h:=actualFirstOptionalExponentMayer_bound432 (A-B)
  calc
    _≤‖Complex.exp (-B)‖*(‖A-B‖*Real.exp ‖A-B‖):=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _≤Real.exp ‖B‖*(‖A-B‖*Real.exp ‖A-B‖):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (by simpa [Complex.neg_re] using Complex.abs_re_le_norm (-B))
    _=_:=by rw [Real.exp_add];ring

theorem actualFirstOptionalExponentMayerDeltaCommonBound432
    (A B:ℂ)(d p:ℝ)(hd:‖A-B‖≤d)(hp:‖B‖≤p):
    ‖actualFirstOptionalExponentMayer432 A-actualFirstOptionalExponentMayer432 B‖≤
      d*Real.exp (p+d):=
  (actualFirstOptionalExponentMayerDelta432 A B).trans
    (mul_le_mul hd (Real.exp_le_exp.mpr (add_le_add hp hd)) (Real.exp_nonneg _)
      ((norm_nonneg _).trans hd))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstOptionalExponentMayerDelta432
