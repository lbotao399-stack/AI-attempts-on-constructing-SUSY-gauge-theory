import ExactContacts.MeanShift

/-!
# A Lipschitz estimate for the mean action with the physical partition retained
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

variable {ε : ℝ}

theorem response_value (s : 0 ≤ β) (v : 0 ≤ β+t) :
    (∫ U, l.response β t U * l.W β U ∂linkMeasure n) =
      (l.average (β+t) - l.average β) * (l.factor β t * l.Z (β+t)) := by
  simp only [l.impulse]
  rw [integral_sub ((l.test_int (β+t) (l.deviation_cont β)).const_mul _)
    (l.test_int β (l.deviation_cont β)),l.deviation_zero s,sub_zero,integral_const_mul]
  simp only [deviation,sub_mul]
  rw [integral_sub (l.test_int (β+t) (deficit_continuous P)) ((l.integrable (β+t)).const_mul _),
    integral_const_mul,←l.average_int (β+t) v]
  unfold Z
  ring

theorem response_price (g : l.Stable β h ε) (u : |t| ≤ h/2) :
    h^2 * |∫ U, l.response β t U * l.W β U ∂linkMeasure n| ≤
      17*ε^2 * |t| * l.Z β := by
  have a := l.test_int β (l.second_continuous β t)
  have b := l.test_int β ((l.deviation_cont β).pow 2)
  have p := norm_integral_le_of_norm_le (f:=fun U => l.response β t U*l.W β U)
    ((a.add b).const_mul |t|) (by
      refine .of_forall fun U => ?_
      simp only [Pi.add_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (l.nn β U)]
      rw [←add_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (l.response_le β t U) (l.nn _ _))
  simp only [Pi.add_apply,Real.norm_eq_abs] at p
  rw [integral_const_mul,integral_add a b] at p
  apply (mul_le_mul_of_nonneg_left p (sq_nonneg h)).trans
  have j := mul_le_mul_of_nonneg_left (add_le_add (l.tilted_second g u) g.1) (abs_nonneg t)
  linarith only [j]

theorem response_bound (g : l.Stable β h ε) (s : 0 ≤ β-h) (u : |t| ≤ h/2) :
    h^2 * |l.average (β+t)-l.average β| ≤ 17*ε^2 * |t| := by
  have d := abs_le.mp u
  have q : 0 ≤ β := by linarith
  have p := l.response_price g u
  have r : 0 < l.Z β := l.positive _ q
  have y : l.Z β ≤ l.factor β t * l.Z (β+t) := l.tangent q t
  rw [l.response_value q (by linarith),abs_mul,abs_of_pos (r.trans_le y),←mul_assoc] at p
  exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left y (by positivity)).trans p) r

end TiltLaw

end ExactContacts.Curvature
