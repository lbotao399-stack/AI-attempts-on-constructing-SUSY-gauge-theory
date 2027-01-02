import ExactContacts.WarmTangent

/-!
# Cancellation of the extensive Wilson term in a ratio of two positive integrals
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

theorem warm_mono (p : 0 < c) (q : c ≤ C) (h : l.warmCost β c) : l.warmCost β C :=
  le_trans h (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le q _)
    (integral_nonneg (l.nn β)))

theorem warm_ratio {A : Bool} (r : TiltLaw n A) {w : ℝ} (a : 0 < w)
    (p : 0 < β) (k : -(β/2) ≤ t) (q : 0 < C) (u : l.warmCost β C) (v : r.warmCost β C) :
    β * |Real.log (w * l.Z (β+t) / r.Z (β+t)) - Real.log (w * l.Z β / r.Z β)| ≤
      2*Real.log C*(|t| * (n:ℝ)^4) := by
  have j : 0 ≤ β+t := by linarith
  have h : 0 < l.Z (β+t) := l.positive _ j
  have s : 0 < l.Z β := l.positive _ p.le
  rw [Real.log_div (mul_pos a h).ne' (show 0 < r.Z (β+t) from r.positive _ j).ne',
    Real.log_div (mul_pos a s).ne' (show 0 < r.Z β from r.positive _ p.le).ne',
    Real.log_mul a.ne' h.ne',Real.log_mul a.ne' s.ne']
  obtain ⟨d,e⟩ := l.warm_secant p k q u
  obtain ⟨f,g⟩ := r.warm_secant p k q v
  have b : max t 0 + max (-t) 0 = |t| := by
    rcases le_total 0 t with y|y
    · rw [max_eq_left y,max_eq_right (neg_nonpos.mpr y),add_zero,abs_of_nonneg y]
    rw [max_eq_right y,max_eq_left (neg_nonneg.mpr y),zero_add,abs_of_nonpos y]
  rw [← abs_of_pos p,←abs_mul,abs_le,abs_of_pos p,←b]
  constructor
  · linarith only [d,g]
  linarith only [e,f]

end TiltLaw

end ExactContacts.Curvature
