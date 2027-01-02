import ExactContacts.WideDisk

/-!
# An exponential moment at the lower endpoint controls the mean on the adjacent interval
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

def warmCost (β C : ℝ) : Prop :=
  (∫ U, Real.exp (β/2*deficit P U) * l.W β U ∂linkMeasure n) ≤ C^(n^4)*l.Z β

theorem excursion (β t : ℝ) :
    (∫ U, Real.exp (t*deficit P U)*l.W β U ∂linkMeasure n) =
      Real.exp (t*(6*(n:ℝ)^4)) * l.Z (β-t) := by
  simp only [l.tilt,integral_const_mul,←Real.exp_nat_mul,Z]
  push_cast
  ring_nf

theorem warm_mean (p : 0 ≤ β) (j : 0 ≤ h) (v : h ≤ β/4) (c : 0 < C)
    (w : l.warmCost β C) :
    β * l.average (β-h) ≤ (4*Real.log C)*(n:ℝ)^4 := by
  have s : 0 ≤ β-h := by linarith
  have e := l.tangent s (h-β/2)
  rw [show β-h+(h-β/2) = β-β/2 by ring] at e
  have r : l.Z β ≤ Real.exp (h*(6*(n:ℝ)^4)) * l.Z (β-h) := by
    rw [←l.excursion]
    exact integral_mono (l.integrable β) (exp_int P _ (l.cont _))
      fun U => le_mul_of_one_le_left (l.nn _ _) (Real.one_le_exp (mul_nonneg j (deficit_nonneg _ _)))
  have a := r.trans (mul_le_mul_of_nonneg_left e (Real.exp_pos _).le)
  rw [warmCost,l.excursion] at w
  have f := mul_le_mul_of_nonneg_left a (Real.exp_pos ((β/2-h)*l.average (β-h))).le
  rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add,
    show (β/2-h)*l.average (β-h)+h*(6*(n:ℝ)^4)+(h-β/2)*(l.average (β-h)-6*(n:ℝ)^4) =
      β/2*(6*(n:ℝ)^4) by ring] at f
  have z := le_of_mul_le_mul_right (f.trans w) (show 0 < l.Z β from l.positive _ p)
  rw [←Real.le_log_iff_exp_le (by positivity),Real.log_pow,Nat.cast_pow] at z
  linarith only [z,mul_le_mul_of_nonneg_right v (l.average_nonneg (β-h))]

end TiltLaw

end ExactContacts.Curvature
