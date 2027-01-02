import ExactContacts.ThermalRatio

/-!
# The integral of a monotone drop pays only the length of the shift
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

variable {a b d : ℝ} {f : ℝ → ℝ}

open intervalIntegral

theorem drop_bound (p : 0 ≤ d) (m : Antitone f) (v : ∀ x, 0 ≤ f x) :
    (∫ x in a..b, (f x - f (x+d))) ≤ d * f a := by
  have q (x y : ℝ) : IntervalIntegrable f volume x y := m.intervalIntegrable
  have z : Antitone (fun x => f (x+d)) := fun _ _ e => m (add_le_add_right e d)
  rw [integral_sub (q a b) z.intervalIntegrable,integral_comp_add_right]
  have j := integral_add_adjacent_intervals (q a b) (q b (b+d))
  have k := integral_add_adjacent_intervals (q a (a+d)) (q (a+d) (b+d))
  have e := integral_nonneg (μ:=volume) (le_add_of_nonneg_right p : b ≤ b+d) (fun x _ => v x)
  have c := integral_mono_on (le_add_of_nonneg_right p) (q a (a+d))
    (_root_.intervalIntegrable_const (c:=f a)) (fun _ h => m h.1)
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at c
  linarith only [j,k,c,e]

end TiltLaw

end ExactContacts.Curvature
