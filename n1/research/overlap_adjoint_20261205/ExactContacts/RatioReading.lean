import ExactContacts.SlopeReading

/-!
# Secants of the original logarithmic P to A ratio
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

open LatticeDag.Energy

def logStep (n : ℕ) [NeZero n] (β t : ℝ) :=
  (Real.log (ratio n (β+t)) - Real.log (ratio n β)) / t

theorem step_difference (b : Geometry) (s : 0 ≤ β) (v : 0 ≤ β+t) :
    logStep b.n β t = (vacuumLaw b true).step β t - (vacuumLaw b false).step β t := by
  rw [logStep,actual_ratio b,Real.log_div (Curvature.positive b true v).ne' (Curvature.positive b false v).ne',
    Real.log_div (Curvature.positive b true s).ne' (Curvature.positive b false s).ne']
  simp only [step,vacuum_Z]
  ring

theorem ratio_step (b : Geometry) (g : ∀ P, Physical b P β h ε) (s : 0 ≤ β-h)
    (u : |t| ≤ h/2) (a : t ≠ 0) :
    h^2 * |logStep b.n β t - logDeriv (ratio b.n) β| ≤ 34*ε^2 * |t| := by
  have d := abs_le.mp u
  have q : 0 ≤ β := by linarith
  have w (P : Bool) := (vacuumLaw b P).step_bound (g P).1 s u a
  simp only [vacuum_average] at w
  rw [step_difference b q (by linarith),action_difference b q]
  let E := fun P => (vacuumLaw b P).step β t - (6*(b.n:ℝ)^4-mean P b.n β)
  rw [show (vacuumLaw b true).step β t - (vacuumLaw b false).step β t -
      (mean false b.n β - mean true b.n β) = E true - E false by unfold E;ring]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg h)).trans
  unfold E
  rw [mul_add]
  exact (add_le_add (w true) (w false)).trans_eq (by ring)

end TiltLaw

end ExactContacts.Curvature
