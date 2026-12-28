import XuGap.CoveredRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Splitting every in-domain physical request into complementary joint marks

There is a single original gauge normalization for the two integrals.
The bare-source version restores the phase in the original order.
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)
  (d : InDomain r q) {m : TupleMark r} {H : ℝ}
  (a : tupleBorel r m) (b : tupleCap r m H)

include d a b

theorem admitted_tuple {W : Family r} (h : FiniteReading r (weighted r W))
    (S : Set r.gaugeConfig) :
    IntegrableOn (markedTuple r W m (occurrences q) []) S (linkMeasure r.geometry.n) := by
  obtain ⟨ys,_,hy,e⟩ := representative_rows r (occurrences_domain d)
  obtain ⟨L,c⟩ := continuous_cap r hy
  rw [tuple_congr r e W b]
  exact (tuple_general r h a b (fun y t => (hy y t).measurable) c [] S).1

theorem admitted_split {W : Family r} (h : FiniteReading r (weighted r W))
    (S : Set r.gaugeConfig) :
    tupleIntegral r W m (occurrences q) [] S + tupleIntegral r W (1-m) (occurrences q) [] S =
      expectation r (weighted r W) q (fun _ => 1) S := by
  have f := admitted_tuple r q d a b h S
  have g := admitted_tuple r q d (tupleBorel_complement r a) b.complement h S
  rw [tupleIntegral,tupleIntegral,← integral_add f g,expectation]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  have e : letters (materialize (occurrences q) U) = blade (q.rows U) := all_occurrences q U
  simp only [tuple_restore,show materialize ([] : List (SourceRow r)) U = [] from rfl,
    List.append_nil,e,density,one_mul]

theorem actual_tuple :
    XuGap.actualU1SourceFunctional r q =
      tupleIntegral r original m (occurrences q) [] Set.univ +
      tupleIntegral r original (1-m) (occurrences q) [] Set.univ := by
  rw [admitted_split r q d a b (original_reading r),same_integral,tested_univ]

theorem actual_tuple_via_source :
    XuGap.actualU1SourceFunctional r q = Complex.I ^ q.degree *
      (tupleIntegral r bareSource m (occurrences q) [] Set.univ +
        tupleIntegral r bareSource (1-m) (occurrences q) [] Set.univ) := by
  rw [admitted_split r q d a b (bare_source_reading r),original_from_phi,restored_source]

#print axioms XuGap.OriginalMeasure.Occupied.admitted_tuple
#print axioms XuGap.OriginalMeasure.Occupied.admitted_split
#print axioms XuGap.OriginalMeasure.Occupied.actual_tuple
#print axioms XuGap.OriginalMeasure.Occupied.actual_tuple_via_source

end XuGap.OriginalMeasure.Occupied
