import XuGap.TupleMass

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Measurability after taking the absolute value at each leaf
-/

variable (r : XuGap.ActualU1FiniteRegulator)

theorem tupleMass_measurable {m : TupleMark r} (hm : tupleBorel r m)
    {W : Family r} (h : wordBorel W) {xs l : List (SourceRow r)}
    (p : rowSetBorel xs) (q : rowSetBorel l) :
    Measurable (fun U =>
      tupleMass U (heights r U) (materialize l U) (materialize xs U) (W U) (m U)) := by
  induction xs generalizing W m with
  | nil =>
    have a : Measurable (fun U => m U []) := hm [] (by simp)
    exact (a.mul (wordBorel_rows h q)).norm
  | cons x xs ih =>
    have a := p x List.mem_cons_self
    have b : rowSetBorel xs := fun y hy => p y (List.mem_cons_of_mem x hy)
    let F := fun U s => tupleMass U (heights r U) (materialize l U) (materialize xs U)
      (front (W U) (x U ᵥ* bAtom r U s)) (fun t => m U (s::t))
    have e : ∀ U, tupleMass U (heights r U) (materialize l U)
        (materialize (x::xs) U) (W U) (m U) = ∑ s ∈ heights r U, F U s := by
      intro U
      rw [materialize_cons,tupleMass]
      apply sum_congr rfl
      intro s hs
      have d := ((mem_heights r s).mp hs).1
      simp only [F,bAtom_eq r d]
    simp only [e]
    apply measurable_height_sum
    intro s hs
    exact ih (tupleBorel_cons r hm hs) (wordBorel_projection h a hs) b

def markedMass (W : Family r) (m : TupleMark r) (xs l : List (SourceRow r)) (U : r.gaugeConfig) :=
  tupleMass U (heights r U) (materialize l U) (materialize xs U) (weighted r W U) (m U)

theorem markedMass_measurable {m : TupleMark r} (hm : tupleBorel r m)
    {W : Family r} (h : FiniteReading r (weighted r W)) {xs l : List (SourceRow r)}
    (p : rowSetBorel xs) (q : rowSetBorel l) : Measurable (markedMass r W m xs l) :=
  tupleMass_measurable r hm (wordBorel_of_finite h) p q


theorem mass_dominates (W : Family r) (m : TupleMark r) (xs l : List (SourceRow r))
    (U : r.gaugeConfig) :
    ‖markedTuple r W m xs l U‖ ≤ markedMass r W m xs l U :=
  tuple_dominated _ _ _ _ _ _

theorem mass_nonneg (W : Family r) (m : TupleMark r) (xs l : List (SourceRow r))
    (U : r.gaugeConfig) :
    0 ≤ markedMass r W m xs l U := tupleMass_nn _ _ _ _ _ _

theorem mass_le (W : Family r) {m : TupleMark r} {H : ℝ} (h : tupleCap r m H)
    (xs l : List (SourceRow r)) (U : r.gaugeConfig) :
    markedMass r W m xs l U ≤ H * multiVariation r W xs l U :=
  tupleMass_bound _ _ _ _ _ _ (h.2 U)

#print axioms XuGap.OriginalMeasure.Occupied.tupleMass_measurable
#print axioms XuGap.OriginalMeasure.Occupied.markedMass_measurable
#print axioms XuGap.OriginalMeasure.Occupied.mass_dominates
#print axioms XuGap.OriginalMeasure.Occupied.mass_nonneg
#print axioms XuGap.OriginalMeasure.Occupied.mass_le

end XuGap.OriginalMeasure.Occupied
