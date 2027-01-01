import ActualOldNativeCpreDerivativeCap432
import Mathlib.Analysis.Calculus.MeanValue

/-! The physical real fundamental cube lies in every positive half-box.
The straight segment from zero stays in the same genuine analytic box. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set

theorem actualOldNativeComplexBoxConvex432(w:ℝ):Convex ℝ (actualHistoryComplexBox432 w):=by
  intro p hp q hq a b ha hb hab i
  have hpr:= (abs_lt.mp (hp i).1)
  have hqr:= (abs_lt.mp (hq i).1)
  have hpi:= (abs_lt.mp (hp i).2)
  have hqi:= (abs_lt.mp (hq i).2)
  simp only [Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  constructor
  · rw [abs_lt]
    constructor
    · rcases ha.eq_or_lt with h|h
      · subst a;norm_num at hab ⊢;subst b;simpa using hqr.1
      · nlinarith [mul_lt_mul_of_pos_left hpr.1 h,mul_le_mul_of_nonneg_left hqr.1.le hb]
    · rcases ha.eq_or_lt with h|h
      · subst a;norm_num at hab ⊢;subst b;simpa using hqr.2
      · nlinarith [mul_lt_mul_of_pos_left hpr.2 h,mul_le_mul_of_nonneg_left hqr.2.le hb]
  · rw [abs_lt]
    constructor
    · rcases ha.eq_or_lt with h|h
      · subst a;norm_num at hab ⊢;subst b;simpa using hqi.1
      · nlinarith [mul_lt_mul_of_pos_left hpi.1 h,mul_le_mul_of_nonneg_left hqi.1.le hb]
    · rcases ha.eq_or_lt with h|h
      · subst a;norm_num at hab ⊢;subst b;simpa using hqi.2
      · nlinarith [mul_lt_mul_of_pos_left hpi.2 h,mul_le_mul_of_nonneg_left hqi.2.le hb]

theorem actualOldNativeEntryDisplacementFromDerivative432(f:HistMomentum→ℂ)(w K:ℝ)(hw:0<w)
    (hA:∀p∈actualHistoryComplexBox432 w,DifferentiableAt ℂ f p)
    (hB:∀p∈actualHistoryComplexBox432 w,‖fderiv ℂ f p‖≤K)
    (p:HistMomentum)(hp:∀i,|(p i).re|≤Real.pi ∧ (p i).im=0):
    ‖f p-f 0‖≤K*‖p‖:=by
  have h0:(0:HistMomentum)∈actualHistoryComplexBox432 w:=by
    intro i;simp;exact ⟨by positivity,hw⟩
  have hp':p∈actualHistoryComplexBox432 w:=by
    intro i
    exact ⟨(hp i).1.trans_lt (by linarith),by rw [(hp i).2,abs_zero];exact hw⟩
  simpa using (actualOldNativeComplexBoxConvex432 w).norm_image_sub_le_of_norm_fderiv_le hA hB h0 hp'

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeEntryDisplacementFromDerivative432
