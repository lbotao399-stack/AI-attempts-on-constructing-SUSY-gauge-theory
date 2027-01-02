import ExactContacts.SlackDisc
import Mathlib.Analysis.Complex.LocallyUniformLimit
import XuGap.ActualU1SignScalarU01

/-!
# Holomorphic functional calculus with the original binomial coefficients
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01
variable {u v : SU2} {t : ℝ}
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1BlockShiftU01 XuGap.MagneticGrid
variable {n : ℕ} {U V : Config n} {z : ℂ} {δ r : ℝ}
open XuGap.ActualU1SignScalarU01
variable [NeZero n] {A : Op n}

theorem majorant : Summable (fun k : ℕ => (2047/2048:ℝ)^k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem single_term (h : ‖slack A‖ ≤ 2047/2048) (k : ℕ) :
    ‖(signCoeff k : ℂ) • (slack A)^k‖ ≤ (2047/2048:ℝ)^k := by
  rw [norm_smul,Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _) (c_norm k)).trans
    ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) h _))

theorem series_bound (h : ‖slack A‖ ≤ 2047/2048) :
    ‖∑' k : ℕ, (signCoeff k : ℂ) • (slack A)^k‖ ≤ 2048 := by
  have t : Summable (fun k : ℕ => ‖(signCoeff k : ℂ) • (slack A)^k‖) :=
    majorant.of_nonneg_of_le (fun k => norm_nonneg ((signCoeff k : ℂ) • (slack A)^k)) (single_term h)
  refine (norm_tsum_le_tsum_norm t).trans ((t.tsum_le_tsum (single_term h) majorant).trans ?_)
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem polarity_bound (h : ‖slack A‖ ≤ 2047/2048) (b : ‖A‖ ≤ 14) :
    ‖polarity A‖ ≤ 1792 := by
  have s : ‖(1/16:ℂ) • A‖ ≤ 14/16 := by
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans ?_
    norm_num
  exact (norm_mul_le_of_le s (series_bound h)).trans (by norm_num)

theorem series_diff (T : ℂ → Op n)
    (d : ∀ w, ‖w‖ < 2 → DifferentiableAt ℂ T w)
    (b : ∀ w, ‖w‖ < 2 → ‖slack (T w)‖ ≤ 2047/2048) (h : ‖z‖ < 2) :
    DifferentiableAt ℂ (fun w => polarity (T w)) z := by
  let F := fun (k : ℕ) (w : ℂ) => (signCoeff k : ℂ) • slack (T w)^k
  let D := {w : ℂ | ‖w‖ < 2}
  have o : IsOpen D := isOpen_lt continuous_norm continuous_const
  have t (k : ℕ) : DifferentiableOn ℂ (F k) D := by
    intro w i
    have a := d w i
    apply DifferentiableAt.differentiableWithinAt
    unfold F slack
    fun_prop
  have s := Complex.differentiableOn_tsum_of_summable_norm majorant t o
    (fun k w j => single_term (b w j) k)
  exact ((differentiableAt_const _).smul (d z h)).mul (s.differentiableAt (o.mem_nhds h))

end ExactContacts.Radial
