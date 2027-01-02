import ExactContacts.HaarPacking
import LinkVolume.GaugeBounds

/-!
# A Haar tail estimate in the matrix chord
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}

def gaussian (R : ℝ) (u : SU2) : ℝ := Real.exp (-(R * ‖1-fundamental u‖)^2 / 2)

theorem gaussian_pos (R : ℝ) (u : SU2) : 0 < gaussian R u := Real.exp_pos _

theorem gaussian_unit (R : ℝ) (u : SU2) : gaussian R u ≤ 1 :=
  Real.exp_le_one_iff.mpr (by have := sq_nonneg (R * ‖1-fundamental u‖); linarith)

theorem gaussian_continuous (R : ℝ) : Continuous (gaussian R) := by
  unfold gaussian
  exact Real.continuous_exp.comp
    (((continuous_const.mul (continuous_const.sub fundamental_continuous).norm).pow 2).neg.div_const _)

theorem gaussian_finite (R : ℝ) : Integrable (gaussian R) gaugeHaar :=
  (gaussian_continuous R).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem small_tail : Real.exp (-6) ≤ 1/16 := by
  have d : (4:ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  rw [Real.exp_neg,one_div,inv_le_inv₀ (by positivity) (by norm_num),
    show (6:ℝ)=3+3 by norm_num,Real.exp_add]
  nlinarith

theorem gaussian_tail (p : 0 < R) (a : u ∉ linkBall 1 (4/R)) :
    gaussian R u ≤ (1/16) * gaussian (R/2) u := by
  change ¬ ‖fundamental u - (1:Mat2)‖ < 4/R at a
  rw [norm_sub_rev,not_lt,div_le_iff₀' p] at a
  refine le_trans ?_ (mul_le_mul_of_nonneg_right small_tail (gaussian_pos _ _).le)
  rw [gaussian,gaussian,←Real.exp_add,Real.exp_le_exp]
  nlinarith only [pow_le_pow_left₀ (by norm_num) a 2]

def faceAverage (R : ℝ) : ℝ := ∫ u, gaussian R u ∂gaugeHaar

theorem face_recurrence (p : 0 < R) :
    faceAverage R ≤ linkFraction (4/R) + (1/16) * faceAverage (R/2) := by
  have b := (linkBall_open 1 (4/R)).measurableSet
  rw [linkFraction,←integral_indicator_one b,faceAverage,faceAverage,←integral_const_mul]
  have i : Integrable (1 : SU2 → ℝ) gaugeHaar := integrable_const _
  have j := (gaussian_finite (R/2)).const_mul (1/16:ℝ)
  rw [← integral_add (i.indicator b) j]
  refine integral_mono (gaussian_finite _) ((i.indicator b).add j) ?_
  intro u
  dsimp only
  by_cases h : u ∈ linkBall 1 (4/R)
  · rw [indicator_of_mem h]
    exact (gaussian_unit _ _).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (gaussian_pos _ _).le))
  rw [indicator_of_not_mem h, zero_add]
  exact gaussian_tail p h

end ExactContacts.Radial
