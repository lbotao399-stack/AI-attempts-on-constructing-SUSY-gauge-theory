import XuGap.BorelMass

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Events defined by at least one selected height

These indicators include their entire intersection whenever several
positions hit the same window. Each ordered tuple is counted once.
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator) (A : Set ℝ)

def hit (t : List ℝ) : Prop := ∃ s ∈ t, s ∈ A

open Classical in
def hitMark : TupleMark r := fun _ t => if hit A t then 1 else 0

theorem hit_set (h : MeasurableSet A) (s : List (r.gaugeConfig → ℝ))
    (p : ∀ f ∈ s, Measurable f) :
    MeasurableSet {U | hit A (s.map fun f => f U)} := by
  induction s with
  | nil => simp [hit]
  | cons f fs ih =>
    have e : {U | hit A ((f::fs).map fun g => g U)} =
        (f ⁻¹' A) ∪ {U | hit A (fs.map fun g => g U)} := by
      ext U
      simp [hit]
    rw [e]
    exact (h.preimage (p f List.mem_cons_self)).union
      (ih fun g hg => p g (List.mem_cons_of_mem f hg))

theorem hit_borel (h : MeasurableSet A) : tupleBorel r (hitMark r A) := by
  intro s p
  exact Measurable.ite (hit_set r A h s p) measurable_const measurable_const

theorem hit_cap : tupleCap r (hitMark r A) 1 := by
  refine ⟨zero_le_one,fun U t => ?_⟩
  unfold hitMark
  split <;> simp

theorem hit_partition (W : Family r) (xs l : List (SourceRow r)) (U : r.gaugeConfig) :
    markedMass r W (hitMark r A) xs l U + markedMass r W (1-hitMark r A) xs l U =
      multiVariation r W xs l U := by
  apply tupleMass_partition
  intro t
  simp only [Pi.sub_apply,Pi.one_apply,hitMark]
  split <;> simp

theorem miss_cap : tupleCap r (1-hitMark r A) 1 := by
  refine ⟨zero_le_one,fun U t => ?_⟩
  simp only [Pi.sub_apply,Pi.one_apply,hitMark]
  split <;> simp

#print axioms XuGap.OriginalMeasure.Occupied.hit_set
#print axioms XuGap.OriginalMeasure.Occupied.hit_borel
#print axioms XuGap.OriginalMeasure.Occupied.hit_cap
#print axioms XuGap.OriginalMeasure.Occupied.hit_partition
#print axioms XuGap.OriginalMeasure.Occupied.miss_cap

end XuGap.OriginalMeasure.Occupied
