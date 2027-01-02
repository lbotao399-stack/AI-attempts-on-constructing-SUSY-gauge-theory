import ExactContacts.PairDisk

/-!
# Two secants at the Wilson coupling and a sharp bound from the half-temperature moment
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

theorem warm_log (p : 0 < β) (q : 0 < C) (w : l.warmCost β C) :
    Real.log (l.Z (β-β/2)) - Real.log (l.Z β) + β/2*(6*(n:ℝ)^4) ≤
      (n:ℝ)^4 * Real.log C := by
  rw [warmCost,l.excursion] at w
  have a : 0 < l.Z (β-β/2) := l.positive _ (by linarith)
  have b : 0 < l.Z β := l.positive _ p.le
  have g := Real.log_le_log (mul_pos (Real.exp_pos _) a) w
  rw [Real.log_mul (Real.exp_pos _).ne' a.ne', Real.log_exp,
    Real.log_mul (pow_pos q _).ne' b.ne',Real.log_pow,Nat.cast_pow] at g
  linarith only [g]

theorem warm_secant (p : 0 < β) (k : -(β/2) ≤ t) (q : 0 < C) (w : l.warmCost β C) :
    let u := Real.log (l.Z (β+t)) - Real.log (l.Z β) - t*(6*(n:ℝ)^4)
    (-(max t 0)) * (2*(n:ℝ)^4*Real.log C) ≤ β*u ∧
      β*u ≤ max (-t) 0 * (2*(n:ℝ)^4*Real.log C) := by
  dsimp only
  have d : 0 ≤ β+t := by linarith
  have a : 0 ≤ β + -(β/2) := by linarith
  have e := l.warm_log p q w
  obtain ⟨s,v⟩ := l.tangent_log p.le d
  have j := mul_le_mul_of_nonneg_left s p.le
  have r := mul_le_mul_of_nonneg_left v p.le
  rcases le_total 0 t with y|y
  · rw [max_eq_left y,max_eq_right (neg_nonpos.mpr y)]
    have h := (l.tangent_log p.le a).1
    rw [←sub_eq_add_neg] at h
    have b : β*l.average β ≤ 2*(n:ℝ)^4*Real.log C := by linarith only [e,h]
    constructor
    · linarith only [j,mul_le_mul_of_nonneg_left b y]
    linarith only [r,mul_nonneg p.le (mul_nonneg y (l.average_nonneg (β+t)))]
  rw [max_eq_right y,max_eq_left (neg_nonneg.mpr y)]
  have h := (l.tangent_log d (t:= -(β/2)-t) (by linarith)).1
  rw [show β+t+(-(β/2)-t)=β-β/2 by ring] at h
  constructor
  · linarith only [j,mul_nonneg p.le (mul_nonneg (neg_nonneg.mpr y) (l.average_nonneg β))]
  linarith only [mul_le_mul_of_nonneg_left h (neg_nonneg.mpr y),
    mul_le_mul_of_nonneg_left e (neg_nonneg.mpr y),mul_le_mul_of_nonneg_left v (show 0 ≤ β/2+t by linarith)]

end TiltLaw

end ExactContacts.Curvature
