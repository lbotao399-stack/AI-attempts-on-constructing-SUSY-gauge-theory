import XuGap.TensorVariation
import XuGap.BorelWords
import XuGap.BorelTotal

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Families with measurable fixed-word coefficients

Prepending a measurable row preserves the property. No choice of
an eigenbasis, chart on the gauge orbit, or positive vacuum is needed.
-/

variable {r : XuGap.ActualU1FiniteRegulator}

def wordBorel (W : Family r) :=
  ∀ l : List (Test r.slots), Measurable (fun U => W U (letters l))

def rowSetBorel (l : List (SourceRow r)) : Prop := ∀ x ∈ l, Measurable x

def materialize (l : List (SourceRow r)) (U : r.gaugeConfig) :=
  l.map fun x => x U

theorem materialize_cons (x : SourceRow r) (l : List (SourceRow r)) (U : r.gaugeConfig) :
    materialize (x::l) U = x U :: materialize l U := rfl

theorem wordBorel_of_finite {W : Family r} (h : FiniteReading r W) : wordBorel W :=
  fun l => (h.fixed (letters l)).continuous.measurable

theorem wordBorel_front {W : Family r} (h : wordBorel W) {x : SourceRow r} (hx : Measurable x) :
    wordBorel (r := r) (fun U => front (W U) (x U)) := by
  intro l
  simp only [front_read,first_read,dotProduct]
  exact Finset.measurable_sum univ fun i _ =>
    (measurable_pi_iff.mp hx i).mul (h (unitRow i :: l))

theorem wordBorel_rows {W : Family r} (h : wordBorel W) {l : List (SourceRow r)}
    (p : rowSetBorel l) :
    Measurable (fun U => W U (letters (materialize l U))) := by
  induction l generalizing W with
  | nil => exact h []
  | cons x xs ih =>
    exact ih (wordBorel_front h (p x List.mem_cons_self)) fun y hy =>
      p y (List.mem_cons_of_mem x hy)

theorem wordBorel_projection {W : Family r} (h : wordBorel W) {x : SourceRow r}
    (hx : Measurable x) {s : r.gaugeConfig → ℝ} (hs : Measurable s) :
    wordBorel (r := r) (fun U => front (W U) (x U ᵥ* bAtom r U (s U))) :=
  wordBorel_front h (measurable_pi_iff.mpr (measurable_projected_row r hs hx))

theorem materialize_fixed (l : List (Test r.slots)) (U : r.gaugeConfig) :
    materialize (l.map fun x _ => x) U = l := by
  simp [materialize,Function.comp_def]

theorem fixed_borel (l : List (Test r.slots)) :
    rowSetBorel (r := r) (l.map fun x _ => x) := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact measurable_const

#print axioms XuGap.OriginalMeasure.Occupied.materialize_cons
#print axioms XuGap.OriginalMeasure.Occupied.wordBorel_of_finite
#print axioms XuGap.OriginalMeasure.Occupied.wordBorel_front
#print axioms XuGap.OriginalMeasure.Occupied.wordBorel_rows
#print axioms XuGap.OriginalMeasure.Occupied.wordBorel_projection
#print axioms XuGap.OriginalMeasure.Occupied.materialize_fixed
#print axioms XuGap.OriginalMeasure.Occupied.fixed_borel

end XuGap.OriginalMeasure.Occupied
