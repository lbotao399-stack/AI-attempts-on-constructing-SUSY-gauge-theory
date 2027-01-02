import ActualOldNativeRootLogPathRead432
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
theorem actualOldNativeContourSpeedNorm432(hi t:ℝ):
    ‖actualOldNativeCompressionContourSpeed432 hi t‖=|hi|/2:=by
  unfold actualOldNativeCompressionContourSpeed432
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  have h:(((2*Real.pi:ℂ)*Complex.I*(t:ℂ))).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  rw [h,Real.exp_zero,mul_one,abs_div]
  norm_num

theorem actualOldNativeContourPointNormBounds432(lo hi t:ℝ)(hlo:0<lo)(hhi:0≤hi):
    lo/2≤‖actualOldNativeCompressionContourPoint432 lo hi t‖ ∧
      ‖actualOldNativeCompressionContourPoint432 lo hi t‖≤lo/2+hi:=by
  let c:ℂ:=(((lo+hi)/2:ℝ):ℂ)
  let v:=actualOldNativeCompressionContourSpeed432 hi t
  have hc:‖c‖=(lo+hi)/2:=by dsimp [c];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hv:‖v‖=hi/2:=by dsimp [v];rw [actualOldNativeContourSpeedNorm432,abs_of_nonneg hhi]
  have hpt:actualOldNativeCompressionContourPoint432 lo hi t=c+v:=rfl
  rw [hpt]
  constructor
  · have h:=norm_sub_le (c+v) v
    rw [add_sub_cancel_right,hc,hv] at h
    linarith
  · have h:=norm_add_le c v
    rw [hc,hv] at h
    linarith

def actualOldNativeContourLogBound432(lo hi:ℝ):ℝ:=
  |Real.log (lo/2)|+|Real.log (lo/2+hi)|+Real.pi

theorem actualOldNativeContourLogNormBound432(lo hi t:ℝ)(hlo:0<lo)(hhi:0≤hi):
    ‖Complex.log (actualOldNativeCompressionContourPoint432 lo hi t)‖≤actualOldNativeContourLogBound432 lo hi:=by
  let ζ:=actualOldNativeCompressionContourPoint432 lo hi t
  obtain ⟨hl,hh⟩:=actualOldNativeContourPointNormBounds432 lo hi t hlo hhi
  have hpos:0<‖ζ‖:= (by linarith : 0<lo/2).trans_le hl
  have hlow:=Real.log_le_log (by linarith : 0<lo/2) hl
  have hhigh:=Real.log_le_log hpos hh
  have hR:|(Complex.log ζ).re|≤|Real.log (lo/2)|+|Real.log (lo/2+hi)|:=by
    rw [Complex.log_re]
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log (lo/2)),abs_nonneg (Real.log (lo/2+hi))]
    · linarith [le_abs_self (Real.log (lo/2+hi)),abs_nonneg (Real.log (lo/2))]
  have hI:|(Complex.log ζ).im|≤Real.pi:=abs_le.mpr ⟨(Complex.neg_pi_lt_log_im ζ).le,Complex.log_im_le_pi ζ⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hR hI)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeContourSpeedNorm432
#print axioms Step17Source.Occupied.Marked.actualOldNativeContourPointNormBounds432
#print axioms Step17Source.Occupied.Marked.actualOldNativeContourLogNormBound432
