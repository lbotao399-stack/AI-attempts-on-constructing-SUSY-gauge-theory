import XuGap.WindowSectors

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Total variation and normalized low/high decomposition on every original request
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator) {W : Family r} (w : FiniteReading r (weighted r W))
    (q : XuGap.ActualU1FiniteSourceRequest r) (d : InDomain r q) (S : Set r.gaugeConfig)

include d w

theorem admitted_variation :
    IntegrableOn (multiVariation r W (occurrences q) []) S (linkMeasure r.geometry.n) := by
  have h := (admitted_mass r w q d S (kernelMark_borel r) (hit_cap r _)).1
  have k := (admitted_mass r w q d S (tupleBorel_complement r (kernelMark_borel r))
    (miss_cap r _)).1
  have e : multiVariation r W (occurrences q) [] =
      markedMass r W (kernelMark r) (occurrences q) [] +
      markedMass r W (1-kernelMark r) (occurrences q) [] :=
    funext fun U => (hit_partition r {0} W (occurrences q) [] U).symm
  rw [e]
  exact h.add k

theorem admitted_partition (A : Set ℝ) (a : MeasurableSet A) :
    massIntegral r W (hitMark r A) (occurrences q) [] S +
      massIntegral r W (1-hitMark r A) (occurrences q) [] S =
        ∫ U in S, multiVariation r W (occurrences q) [] U ∂linkMeasure r.geometry.n := by
  have h := (admitted_mass r w q d S (hit_borel r A a) (hit_cap r _)).1
  have k := (admitted_mass r w q d S (tupleBorel_complement r (hit_borel r A a))
    (miss_cap r _)).1
  rw [massIntegral,massIntegral,← integral_add h k]
  exact integral_congr_ae (Filter.Eventually.of_forall (hit_partition r A W _ _))

theorem admitted_rare_price (t : ℝ) :
    massIntegral r W (nearMark r t) (occurrences q) [] S ≤
      ∫ U in S ∩ nearFlag r t, multiVariation r W (occurrences q) [] U
        ∂linkMeasure r.geometry.n := by
  have h := (admitted_mass r w q d S (nearMark_borel r t) (hit_cap r _)).1
  have k := (admitted_variation r w q d S).indicator (near_measurable r t)
  exact (integral_mono h k (nearMark_support r W _ _ t)).trans_eq
    (setIntegral_indicator (near_measurable r t))

#print axioms XuGap.OriginalMeasure.Occupied.admitted_variation
#print axioms XuGap.OriginalMeasure.Occupied.admitted_partition
#print axioms XuGap.OriginalMeasure.Occupied.admitted_rare_price

end XuGap.OriginalMeasure.Occupied
