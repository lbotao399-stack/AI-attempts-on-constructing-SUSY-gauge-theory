import XuGap.ExactNullity

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Identification of the exact kernel restriction

On an active stratum with positive nullity every surviving
fully projected source term hits the kernel, even with contacts.
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator) {W : Family r} (h : radicalLaw r W)
    (q : XuGap.ActualU1FiniteSourceRequest r)

include h

theorem kernel_reading :
    markedTuple r W (kernelMark r) (occurrences q) [] =
      ((modeSector r 0)ᶜ).indicator (density r (weighted r W) q) := by
  funext U
  by_cases a : U ∈ modeSector r 0
  · rw [Set.indicator_of_not_mem (show U ∉ (modeSector r 0)ᶜ from fun k => k a)]
    exact (regular_misses r h _ a).2
  rw [Set.indicator_of_mem (show U ∈ (modeSector r 0)ᶜ from a)]
  have e := tuple_restore r W (kernelMark r) (occurrences q) [] U
  rw [(singular_hits r h _ a).2,add_zero,
    show materialize ([] : List (SourceRow r)) U = [] from rfl,List.append_nil,
    show letters (materialize (occurrences q) U) = blade (q.rows U) from all_occurrences q U] at e
  exact e

theorem kernel_mass :
    markedMass r W (kernelMark r) (occurrences q) [] =
      ((modeSector r 0)ᶜ).indicator (multiVariation r W (occurrences q) []) := by
  funext U
  by_cases a : U ∈ modeSector r 0
  · rw [Set.indicator_of_not_mem (show U ∉ (modeSector r 0)ᶜ from fun k => k a)]
    exact (regular_misses r h _ a).1
  rw [Set.indicator_of_mem (show U ∈ (modeSector r 0)ᶜ from a)]
  have e := hit_partition r {0} W (occurrences q) [] U
  rw [← show kernelMark r = hitMark r {0} from rfl,(singular_hits r h _ a).1,add_zero] at e
  exact e

theorem kernel_integral (S : Set r.gaugeConfig) :
    tupleIntegral r W (kernelMark r) (occurrences q) [] S =
      expectation r (weighted r W) q (fun _ => 1) (S ∩ (modeSector r 0)ᶜ) := by
  rw [tupleIntegral,kernel_reading r h,setIntegral_indicator (sector_measurable r 0).compl]
  simp only [expectation,one_mul]

theorem kernel_mass_integral (S : Set r.gaugeConfig) :
    massIntegral r W (kernelMark r) (occurrences q) [] S =
      ∫ U in S ∩ (modeSector r 0)ᶜ, multiVariation r W (occurrences q) [] U
        ∂linkMeasure r.geometry.n := by
  rw [massIntegral,kernel_mass r h,setIntegral_indicator (sector_measurable r 0).compl]

#print axioms XuGap.OriginalMeasure.Occupied.kernel_reading
#print axioms XuGap.OriginalMeasure.Occupied.kernel_mass
#print axioms XuGap.OriginalMeasure.Occupied.kernel_integral
#print axioms XuGap.OriginalMeasure.Occupied.kernel_mass_integral

end XuGap.OriginalMeasure.Occupied
