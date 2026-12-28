import XuGap.TupleReading
import XuGap.GeneralTensor

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Jointly marked source readings on one gauge history
-/

variable (r : XuGap.ActualU1FiniteRegulator)

abbrev TupleMark := r.gaugeConfig → List ℝ → ℂ

def tupleBorel (m : TupleMark r) : Prop :=
  ∀ s : List (r.gaugeConfig → ℝ), (∀ f ∈ s, Measurable f) →
    Measurable (fun U => m U (s.map fun f => f U))

theorem tupleBorel_cons {m : TupleMark r} (hm : tupleBorel r m) {f : r.gaugeConfig → ℝ}
    (hf : Measurable f) : tupleBorel r (fun U s => m U (f U :: s)) := by
  intro s hs
  apply hm (f::s)
  intro g hg
  rcases List.mem_cons.mp hg with h | h
  · exact h.symm ▸ hf
  · exact hs g h

theorem tupleBorel_complement {m : TupleMark r} (hm : tupleBorel r m) :
    tupleBorel r (1-m) :=
  fun s hs => measurable_const.sub (hm s hs)

theorem tupleValue_measurable {m : TupleMark r} (hm : tupleBorel r m)
    {W : Family r} (h : wordBorel W) {xs l : List (SourceRow r)}
    (p : rowSetBorel xs) (q : rowSetBorel l) :
    Measurable (fun U =>
      tupleValue U (heights r U) (materialize l U) (materialize xs U) (W U) (m U)) := by
  induction xs generalizing W m with
  | nil =>
    have a : Measurable (fun U => m U []) := hm [] (by simp)
    exact a.mul (wordBorel_rows h q)
  | cons x xs ih =>
    have a := p x List.mem_cons_self
    have b : rowSetBorel xs := fun y hy => p y (List.mem_cons_of_mem x hy)
    let F := fun U s => tupleValue U (heights r U) (materialize l U) (materialize xs U)
      (front (W U) (x U ᵥ* bAtom r U s)) (fun t => m U (s::t))
    have e : ∀ U, tupleValue U (heights r U) (materialize l U)
        (materialize (x::xs) U) (W U) (m U) = ∑ s ∈ heights r U, F U s := by
      intro U
      rw [materialize_cons,tupleValue]
      apply sum_congr rfl
      intro s hs
      have d := ((mem_heights r s).mp hs).1
      simp only [F,bAtom_eq r d]
    simp only [e]
    apply measurable_height_sum
    intro s hs
    exact ih (tupleBorel_cons r hm hs) (wordBorel_projection h a hs) b

def markedTuple (W : Family r) (m : TupleMark r) (xs l : List (SourceRow r)) (U : r.gaugeConfig) :=
  tupleValue U (heights r U) (materialize l U) (materialize xs U) (weighted r W U) (m U)

theorem markedTuple_measurable {m : TupleMark r} (hm : tupleBorel r m)
    {W : Family r} (h : FiniteReading r (weighted r W)) {xs l : List (SourceRow r)}
    (p : rowSetBorel xs) (q : rowSetBorel l) : Measurable (markedTuple r W m xs l) :=
  tupleValue_measurable r hm (wordBorel_of_finite h) p q

#print axioms XuGap.OriginalMeasure.Occupied.tupleBorel_cons
#print axioms XuGap.OriginalMeasure.Occupied.tupleBorel_complement
#print axioms XuGap.OriginalMeasure.Occupied.tupleValue_measurable
#print axioms XuGap.OriginalMeasure.Occupied.markedTuple_measurable

end XuGap.OriginalMeasure.Occupied
