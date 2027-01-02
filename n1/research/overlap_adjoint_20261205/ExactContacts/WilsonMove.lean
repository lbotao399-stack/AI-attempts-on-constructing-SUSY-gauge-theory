import ExactContacts.WilsonTail

/-!
# The physical complex disk without an exceptional set of couplings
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

theorem warm_excursion (p : 0 < β) (j : 0 ≤ h) (k : h ≤ β/2) (q : 0 < C)
    (w : l.warmCost β C) (r : 2*Real.log C*(h*(n:ℝ)^4) ≤ β*x) :
    (∫ U, Real.exp (h * deficit P U)*l.W β U ∂linkMeasure n) ≤ Real.exp x * l.Z β := by
  rw [l.excursion]
  have a : 0 < l.Z (β-h) := l.positive _ (by linarith)
  have b : 0 < l.Z β := l.positive _ p.le
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) a) (mul_pos (Real.exp_pos _) b),
    Real.log_mul (Real.exp_pos _).ne' a.ne',Real.log_mul (Real.exp_pos _).ne' b.ne',
    Real.log_exp,Real.log_exp]
  have e := (l.warm_secant p (neg_le_neg k) q w).2
  rw [neg_neg,max_eq_left j,←sub_eq_add_neg] at e
  apply le_of_mul_le_mul_left _ p
  linarith only [e,r]

theorem wilson_move {z : ℂ} (p : 0 < β) (k : ‖z‖ ≤ β/2) (q : 0 < C)
    (w : l.warmCost β C) (r : 2*Real.log C*(‖z‖*(n:ℝ)^4) ≤ β*x) :
    ‖l.wilson β z - (l.Z β:ℂ)‖ ≤ (Real.exp x-1)*l.Z β := by
  rw [sub_one_mul]
  exact (l.wilson_error _ _).trans (sub_le_sub_right
    (l.warm_excursion p (norm_nonneg _) k q w r) _)

theorem wilson_real (β t : ℝ) :
    l.wilson β t = ↑(Real.exp (-t*(6*(n:ℝ)^4)) * l.Z (β+t)) := by
  rw [wilson,Z,←integral_const_mul,←integral_complex_ofReal]
  apply integral_congr_ae
  refine .of_forall fun U => ?_
  dsimp only
  rw [←l.coupled,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

end TiltLaw

end ExactContacts.Curvature
