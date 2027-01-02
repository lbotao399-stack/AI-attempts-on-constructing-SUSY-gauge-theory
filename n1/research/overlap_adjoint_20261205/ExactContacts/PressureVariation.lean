import ExactContacts.EnergyCriterion

/-!
# Control of the logarithm of the physical ratio under an absolute coupling perturbation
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

theorem positive_ratio (b : Geometry) (a : 0 ≤ β) : 0 < ratio b.n β := by
  rw [actual_ratio b]
  exact div_pos (Curvature.positive b true a) (Curvature.positive b false a)

theorem tangent_abs (s : 0 ≤ β) (v : 0 ≤ β+t) :
    |Real.log (l.Z (β+t)) - Real.log (l.Z β) - t*(6*(n:ℝ)^4)| ≤
      |t| * max (l.average β) (l.average (β+t)) := by
  obtain ⟨a,b⟩ := l.tangent_log s v
  have r := mul_le_mul_of_nonneg_left (le_max_left (l.average β) (l.average (β+t))) (abs_nonneg t)
  have q := mul_le_mul_of_nonneg_left (le_max_right (l.average β) (l.average (β+t))) (abs_nonneg t)
  exact abs_le.mpr ⟨by linarith only [r,a,mul_le_mul_of_nonneg_right (le_abs_self t) (l.average_nonneg β)],
    by linarith only [q,b,mul_le_mul_of_nonneg_right (neg_le_abs t) (l.average_nonneg (β+t))]⟩

theorem log_pair (b : Geometry) (a : 0 ≤ x) (e : x ≤ β) (v : x ≤ β+t)
    (w : ∀ P, x * mean P b.n x ≤ C*(b.n:ℝ)^4) :
    x * |Real.log (ratio b.n (β+t)) - Real.log (ratio b.n β)| ≤ 2*C*(|t| * (b.n:ℝ)^4) := by
  let D := fun P => Real.log (mass P b.n (β+t))-Real.log (mass P b.n β) - t*(6*(b.n:ℝ)^4)
  have z (P : Bool) : x*|D P| ≤ |t| * (C*(b.n:ℝ)^4) := by
    let l := vacuumLaw b P
    have h := l.tangent_abs (a.trans e) (a.trans v)
    have p := (mul_le_mul_of_nonneg_left h a)
    simp only [l,vacuum_Z] at p
    refine p.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
      (max_le (l.antitone a (a.trans e) e) (l.antitone a (a.trans v) v)) a) ?_) (abs_nonneg _)
    rw [show l = _ from rfl,vacuum_average]
    exact w P
  rw [actual_ratio b,Real.log_div (Curvature.positive b true (a.trans v)).ne'
    (Curvature.positive b false (a.trans v)).ne',
    Real.log_div (Curvature.positive b true (a.trans e)).ne' (Curvature.positive b false (a.trans e)).ne']
  have g := mul_le_mul_of_nonneg_left (abs_sub (D true) (D false)) a
  rw [mul_add] at g
  apply le_trans _ ((g.trans (add_le_add (z true) (z false))).trans_eq (by ring))
  apply le_of_eq
  unfold D
  ring_nf

end TiltLaw

end ExactContacts.Curvature
