import ExactContacts.RatioReading

/-!
# One scale for the physical energy and all two-sided real differences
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

def region (n : ℕ) [NeZero n] (β r ε : ℝ) : Prop :=
  ∀ t : ℝ, t ≠ 0 → |t| ≤ r →
    |logStep n β t - logDeriv (ratio n) β| ≤ ε ∧
    |logDeriv (ratio n) (β+t) - logDeriv (ratio n) β| ≤ ε

theorem ratio_move (b : Geometry) (g : ∀ P, Physical b P β h ε) (s : 0 ≤ β-h)
    (u : |t| ≤ h/2) :
    h^2 * |logDeriv (ratio b.n) (β+t) - logDeriv (ratio b.n) β| ≤ 34*ε^2 * |t| := by
  have d := abs_le.mp u
  have w (P : Bool) := (vacuumLaw b P).response_bound (g P).1 s u
  simp only [vacuum_average] at w
  rw [action_difference b (by linarith),action_difference b (by linarith)]
  rw [sub_sub_sub_comm]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg h)).trans
  rw [mul_add]
  exact (add_le_add (w false) (w true)).trans_eq (by ring)

theorem region_of (b : Geometry) (g : ∀ P, Physical b P β h ε)
    (s : 0 ≤ β-h) (r : ℝ) (a : r ≤ h/2) (v : r ≤ h^2) :
    region b.n β r (34*ε^2) := by
  intro t w u
  have p := lt_of_lt_of_le (abs_pos.mpr w) (u.trans v)
  have e : 34*ε^2 * |t| ≤ h^2*(34*ε^2) :=
    (mul_le_mul_of_nonneg_left (u.trans v) (by positivity)).trans_eq (mul_comm _ _)
  exact ⟨le_of_mul_le_mul_left ((ratio_step b g s (u.trans a) w).trans e) p,
    le_of_mul_le_mul_left ((ratio_move b g s (u.trans a)).trans e) p⟩

end TiltLaw

end ExactContacts.Curvature
