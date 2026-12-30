import XuGap.WardImbalanceComplex
import XuGap.WardImbalanceRotate

/-!
# Every real projection is bounded by the same complex ratio
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

variable (hm : 0 < m)
include hm

theorem char_int (z : ℂ) :
    Integrable (fun U => Complex.exp (z*(indexValue r U:ℂ)/2)) (law r m) := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  have h : Continuous (fun U => Complex.exp (z*(chargeValue r U:ℂ)/2)) := by
    have hc := charge_cont r
    fun_prop
  refine (h.integrable_of_hasCompactSupport (μ := law r m)
    (HasCompactSupport.of_compactSpace _)).congr ?_
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  simp only [charge_agrees r U hu,Complex.ofReal_intCast]

theorem project_as_re (s a : ℝ) :
    project r m s a =
      (Complex.exp (-(angle s * (a:ℂ)/2)) * characteristic r m (angle s)).re := by
  rw [characteristic_eq r m hm,← integral_const_mul,project]
  have hh := Complex.reCLM.integral_comp_comm
    ((char_int r m hm (angle s)).const_mul (Complex.exp (-(angle s * (a:ℂ)/2))))
  simp only [Complex.reCLM_apply] at hh
  rw [← hh]
  apply integral_congr_ae
  filter_upwards with U
  have he : -(angle s * (a:ℂ)/2) + angle s * (indexValue r U:ℂ) / 2 =
      ((s * ((indexValue r U:ℝ)-a)/2 : ℝ):ℂ) * Complex.I := by
    unfold angle
    push_cast
    ring
  rw [← Complex.exp_add,he,Complex.exp_ofReal_mul_I_re,line]

theorem project_norm (s a : ℝ) :
    |project r m s a| ≤ ‖characteristic r m (angle s)‖ := by
  rw [project_as_re r m hm]
  apply le_trans (Complex.abs_re_le_norm _)
  rw [norm_mul,Complex.norm_exp]
  simp [angle]

#print axioms XuGap.WardImbalance.char_int
#print axioms XuGap.WardImbalance.project_as_re
#print axioms XuGap.WardImbalance.project_norm

end XuGap.WardImbalance
