import XuGap.PhysicalIntegral
import XuGap.SaturatedCuts

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A measured contact witness for each original source

The support set is defined by the physical centered word. No
statement about a pointwise ratio to the vacuum is used here.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)
    (q : XuGap.ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)

def matchedAt (U : r.gaugeConfig) : Prop :=
  gaugeDensity r.beta U ≠ 0 ∧ c U ≠ 0 ∧
  ∃ s, Matches touched (List.ofFn (q.rows U)) s ∧ Surviving r U s ∧
    occupiedPhi r U (letters s) ≠ 0

theorem matched_when_nonzero (U : r.gaugeConfig) (h : c U * sourceDensity r q U ≠ 0) :
    matchedAt r q c U := by
  obtain ⟨b,t⟩ := mul_ne_zero_iff.mp h
  have a : gaugeDensity r.beta U ≠ 0 := fun z => t (by simp [sourceDensity,z])
  rw [from_phi,restored_source,density,weighted_apply] at t
  obtain ⟨_,_,s⟩ := (by simpa only [mul_ne_zero_iff] using t :
    Complex.I ^ q.degree ≠ 0 ∧ scalarWeight r U ≠ 0 ∧ bareSource U (blade (q.rows U)) ≠ 0)
  refine ⟨a,b,?_⟩
  rw [phi_source]
  exact raw_witness r U a _ (by rwa [letters_blade])

theorem measured_match (S : Set r.gaugeConfig) (h : tested r q c S ≠ 0) :
    0 < ((linkMeasure r.geometry.n).restrict S) {U | matchedAt r q c U} :=
  positive_support _ (F := fun U => c U * sourceDensity r q U)
    (matched_when_nonzero r q c) h

theorem measured_original (h : XuGap.actualU1SourceFunctional r q ≠ 0) :
    0 < linkMeasure r.geometry.n {U | matchedAt r q (fun _ => 1) U} := by
  rw [← tested_univ] at h
  simpa only [Measure.restrict_univ] using measured_match r q _ Set.univ h

#print axioms XuGap.OriginalMeasure.Occupied.matched_when_nonzero
#print axioms XuGap.OriginalMeasure.Occupied.measured_match
#print axioms XuGap.OriginalMeasure.Occupied.measured_original

end XuGap.OriginalMeasure.Occupied
