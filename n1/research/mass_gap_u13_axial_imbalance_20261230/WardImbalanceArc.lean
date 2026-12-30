import XuGap.WardImbalanceRays
import XuGap.WardImbalanceEqual

/-!
# Opposite rays remove the imaginary part of each scalar
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

theorem project_neg (s a : ℝ) : project r m (-s) a = project r m s a := by
  simp only [project,line,neg_mul,neg_div,Real.cos_neg]

variable (hm : 0 < m)
include hm

theorem arc_norm {A B : ℂ} {s D : ℝ} (h : arc r m A B D s) (a : ℝ) :
    |project r m s a| ≤ Real.exp (D-damping s*(A.re+B.re)) := by
  have hf := (project_norm r m hm s a).trans (restore r m h.1)
  have hb := (project_norm r m hm (-s) a).trans (restore r m h.2)
  rw [project_neg] at hb
  by_cases he : 1 * (counter A B (angle s)).re+D ≤ D-damping s*(A.re+B.re)
  · exact hf.trans (Real.exp_le_exp.mpr he)
  exact hb.trans (Real.exp_le_exp.mpr (by linarith only [he,phase_counter A B s]))

theorem signal_project : signal r m = project r m (Real.pi/2) 0 := by
  rw [signal_eq r m hm,project]
  apply integral_congr_ae
  filter_upwards with U
  rw [line,wave,sub_zero,show Real.pi/2*(indexValue r U:ℝ)/2 =
    Real.pi*(indexValue r U:ℝ)/4 by ring]

theorem half_arc {A B : ℂ} {D : ℝ} (h : arc r m A B D (Real.pi/2)) :
    phaseBound r m A.re B.re D := by
  have hd : damping (Real.pi/2) = 2 := by
    rw [damping,show 2*(Real.pi/2) = Real.pi by ring,Real.cos_pi]
    norm_num
  have hx := pow_le_pow_left₀ (abs_nonneg _) (arc_norm r m hm h 0) 2
  rw [sq_abs,← signal_project r m hm,hd,pow_two (Real.exp _),← Real.exp_add,
    show D-2*(A.re+B.re)+(D-2*(A.re+B.re)) = -4*(A.re+B.re)+2*D by ring] at hx
  exact hx

#print axioms XuGap.WardImbalance.project_neg
#print axioms XuGap.WardImbalance.arc_norm
#print axioms XuGap.WardImbalance.signal_project
#print axioms XuGap.WardImbalance.half_arc

end XuGap.WardImbalance
