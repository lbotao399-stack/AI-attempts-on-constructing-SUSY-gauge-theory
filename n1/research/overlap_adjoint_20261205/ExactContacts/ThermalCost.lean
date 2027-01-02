import ExactContacts.TiltMoment

/-!
# Variance and the square norm of the centered change of density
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

def multiplier (β : ℝ) (z : ℂ) (U : Config n) :=
  Complex.exp (-z * (l.deviation β U : ℂ))

theorem multiplier_cont (β : ℝ) (z : ℂ) : Continuous (l.multiplier β z) :=
  (continuous_const.mul (Complex.continuous_ofReal.comp (l.deviation_cont β))).cexp

theorem complex_change (s : 0 ≤ β-h) (p : 0 ≤ h) (a : l.change β h ≤ 1/2)
    {z : ℂ} (u : ‖z‖ ≤ h/2) :
    (∫ U, ‖l.multiplier β z U-1‖^2 * l.W β U ∂linkMeasure n) ≤ 32*l.change β h*l.Z β := by
  refine l.change_integral s p a (((l.multiplier_cont β z).sub continuous_const).norm.pow 2)
    fun U => ?_
  have q : ‖-z * (l.deviation β U : ℂ)‖ ≤ |h/2*l.deviation β U| := by
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (show 0 ≤ h/2 by positivity)]
    exact mul_le_mul_of_nonneg_right u (abs_nonneg _)
  have v := square_phase q
  rwa [←mul_assoc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),←neg_mul] at v

theorem variance_change (s : 0 ≤ β-h) (p : 0 ≤ h) (a : l.change β h ≤ 1/2) :
    h^2 * (∫ U, l.deviation β U ^2 * l.W β U ∂linkMeasure n) ≤
      8*l.change β h*l.Z β := by
  have v : Continuous (fun U => 4*(h*l.deviation β U)^2) :=
    continuous_const.mul ((continuous_const.mul (l.deviation_cont β)).pow 2)
  have e := l.change_integral s p a v fun U => by
    rw [neg_mul]
    linarith only [real_center (h*l.deviation β U)]
  simp only [mul_pow,mul_assoc] at e
  rw [integral_const_mul,integral_const_mul] at e
  linarith only [e]

end TiltLaw

end ExactContacts.Curvature
