import XuGap.KernelSector

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Projection away from the kernel selects exactly the regular sector

The indicator is applied to the gauge-normalized polynomial itself.
This does not replace the original denominator by a restricted one.
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator) {W : Family r} (h : radicalLaw r W)
    (q : XuGap.ActualU1FiniteSourceRequest r)

include h

theorem regular_reading :
    markedTuple r W (1-kernelMark r) (occurrences q) [] =
      (modeSector r 0).indicator (density r (weighted r W) q) := by
  funext U
  by_cases a : U ∈ modeSector r 0
  · rw [Set.indicator_of_mem a]
    have e := tuple_restore r W (kernelMark r) (occurrences q) [] U
    rw [(regular_misses r h _ a).2,zero_add,
      show materialize ([] : List (SourceRow r)) U = [] from rfl,List.append_nil,
      show letters (materialize (occurrences q) U) = blade (q.rows U) from all_occurrences q U] at e
    exact e
  rw [Set.indicator_of_not_mem a]
  exact (singular_hits r h _ a).2

theorem regular_mass :
    markedMass r W (1-kernelMark r) (occurrences q) [] =
      (modeSector r 0).indicator (multiVariation r W (occurrences q) []) := by
  funext U
  by_cases a : U ∈ modeSector r 0
  · rw [Set.indicator_of_mem a]
    have e := hit_partition r {0} W (occurrences q) [] U
    rw [← show kernelMark r = hitMark r {0} from rfl,(regular_misses r h _ a).1,zero_add] at e
    exact e
  rw [Set.indicator_of_not_mem a]
  exact (singular_hits r h _ a).1

theorem regular_integral (S : Set r.gaugeConfig) :
    tupleIntegral r W (1-kernelMark r) (occurrences q) [] S =
      expectation r (weighted r W) q (fun _ => 1) (S ∩ modeSector r 0) := by
  rw [tupleIntegral,regular_reading r h,setIntegral_indicator (sector_measurable r 0)]
  simp only [expectation,one_mul]

theorem regular_mass_integral (S : Set r.gaugeConfig) :
    massIntegral r W (1-kernelMark r) (occurrences q) [] S =
      ∫ U in S ∩ modeSector r 0, multiVariation r W (occurrences q) [] U
        ∂linkMeasure r.geometry.n := by
  rw [massIntegral,regular_mass r h,setIntegral_indicator (sector_measurable r 0)]

#print axioms XuGap.OriginalMeasure.Occupied.regular_reading
#print axioms XuGap.OriginalMeasure.Occupied.regular_mass
#print axioms XuGap.OriginalMeasure.Occupied.regular_integral
#print axioms XuGap.OriginalMeasure.Occupied.regular_mass_integral

end XuGap.OriginalMeasure.Occupied
