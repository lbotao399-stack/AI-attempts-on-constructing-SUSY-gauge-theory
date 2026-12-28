import XuGap.AdmittedMass

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Stability in the mark under a common positive majorant
-/

variable {n : ℕ} [NeZero n] (U : Config n) (S : Finset ℝ)
    (l xs : List (Test (Slot n))) (W : Ket (Slot n))

theorem tupleMass_mono {m p : List ℝ → ℂ} (h : ∀ t, ‖m t‖ ≤ ‖p t‖) :
    tupleMass U S l xs W m ≤ tupleMass U S l xs W p := by
  induction xs generalizing W m p with
  | nil =>
    rw [tupleMass,tupleMass,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (h []) (norm_nonneg _)
  | cons x xs ih =>
    rw [tupleMass,tupleMass]
    exact sum_le_sum fun s _ => ih _ fun t => h (s::t)

theorem tupleMass_subadd {m p q : List ℝ → ℂ} (h : ∀ t, ‖m t‖ ≤ ‖p t‖ + ‖q t‖) :
    tupleMass U S l xs W m ≤ tupleMass U S l xs W p + tupleMass U S l xs W q := by
  induction xs generalizing W m p q with
  | nil =>
    rw [tupleMass,tupleMass,tupleMass,norm_mul,norm_mul,norm_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (h []) (norm_nonneg _)
  | cons x xs ih =>
    rw [tupleMass,tupleMass,tupleMass,← sum_add_distrib]
    exact sum_le_sum fun s _ => ih _ fun t => h (s::t)

variable (r : XuGap.ActualU1FiniteRegulator) (W' : Family r)
    {f g h : TupleMark r} (ys z : List (SourceRow r))

theorem tuple_difference (b : ∀ V t, ‖f V t - g V t‖ ≤ ‖h V t‖) (V : r.gaugeConfig) :
    ‖markedTuple r W' f ys z V - markedTuple r W' g ys z V‖ ≤
      markedMass r W' h ys z V := by
  have e : markedTuple r W' f ys z V - markedTuple r W' g ys z V =
      markedTuple r W' (f-g) ys z V := by
    rw [sub_eq_iff_eq_add,← tuple_add_mark,sub_add_cancel]
  rw [e]
  exact (mass_dominates r W' _ _ _ _).trans (tupleMass_mono _ _ _ _ _ (b V))

theorem mass_difference (b : ∀ V t, ‖f V t - g V t‖ ≤ ‖h V t‖) (V : r.gaugeConfig) :
    |markedMass r W' f ys z V - markedMass r W' g ys z V| ≤
      markedMass r W' h ys z V := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add',markedMass,markedMass,markedMass]
    exact tupleMass_subadd _ _ _ _ _ fun t =>
      sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans (b V t))
  · rw [sub_le_iff_le_add',markedMass,markedMass,markedMass]
    apply tupleMass_subadd
    intro t
    rw [← sub_le_iff_le_add']
    exact (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le (b V t))

#print axioms XuGap.OriginalMeasure.Occupied.tupleMass_mono
#print axioms XuGap.OriginalMeasure.Occupied.tupleMass_subadd
#print axioms XuGap.OriginalMeasure.Occupied.tuple_difference
#print axioms XuGap.OriginalMeasure.Occupied.mass_difference

end XuGap.OriginalMeasure.Occupied
