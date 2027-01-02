import ExactContacts.CenterTilt

/-!
# The change in mean action controls both exponential tails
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

theorem transfer (s : 0 ≤ β+t) :
    Real.exp (t*(l.average β - 6*(n:ℝ)^4)) * l.Z (β+t) ≤
      Real.exp (t*(l.average β - l.average (β+t))) * l.Z β := by
  have a := l.tangent s (-t)
  rw [add_neg_cancel_right] at a
  apply (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans_eq
  rw [←mul_assoc,←Real.exp_add]
  ring_nf

theorem monotone_cost (p : 0 ≤ β) (s : 0 ≤ β+t) :
    0 ≤ t*(l.average β - l.average (β+t)) := by
  have a := (l.tangent p t).trans (l.transfer s)
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_right (by rw [Real.exp_zero,one_mul];exact a)
    (show 0 < l.Z β from l.positive β p))

theorem antitone : AntitoneOn l.average (Set.Ici 0) := by
  intro x p y _ e
  rcases e.eq_or_lt with j|j
  · rw [j]
  have g : 0 ≤ x+(y-x) := by rw [add_sub_cancel]; exact (show 0 ≤ x from p).trans e
  have v := l.monotone_cost p g
  rw [add_sub_cancel] at v
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right v (sub_pos.mpr j))

def change (β h : ℝ) := h*(l.average (β-h) - l.average (β+h))

theorem shift_bound (s : 0 ≤ β+t) (g : t*(l.average β - l.average (β+t)) ≤ x) :
    (∫ U, Real.exp (-t*l.deviation β U) * l.W β U ∂linkMeasure n) ≤
      Real.exp x * l.Z β := by
  rw [l.tilt_identity]
  exact (l.transfer s).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr g)
    (integral_nonneg (l.nn _)))

theorem both_tails (s : 0 ≤ β-h) (p : 0 ≤ h) :
    (∫ U, Real.exp (h*l.deviation β U) * l.W β U ∂linkMeasure n) ≤
      Real.exp (l.change β h) * l.Z β ∧
    (∫ U, Real.exp (-h*l.deviation β U) * l.W β U ∂linkMeasure n) ≤
      Real.exp (l.change β h) * l.Z β := by
  have u := s.trans (sub_le_self _ p)
  have j : 0 ≤ β+h := by positivity
  constructor
  · have v : 0 ≤ β + -h := s
    have q := mul_le_mul_of_nonneg_left (l.antitone u j (le_add_of_nonneg_right p)) p
    have a := l.shift_bound (x:=l.change β h) v (by
      unfold change
      rw [← sub_eq_add_neg]
      linarith only [q])
    simpa only [neg_neg] using a
  exact l.shift_bound j (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (l.antitone s u (sub_le_self _ p)) _) p)

end TiltLaw

end ExactContacts.Curvature
