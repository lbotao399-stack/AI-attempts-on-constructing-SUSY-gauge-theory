import XuGap.ModeSector
import XuGap.SourceDomain

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Undo the sector split without conditional normalization
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)

/-- Contributions to the original request, indexed by actual mode count. -/
def byModes (k : ℕ) : ℂ :=
  ∫ U in modeSector r k, sourceDensity r q U ∂linkMeasure r.geometry.n

theorem pointwise_sectors (U : r.gaugeConfig) :
    (∑ k ∈ range (slotCount r.geometry.n + 1),
      (modeSector r k).indicator (sourceDensity r q) U) = sourceDensity r q U := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [modeSector,Set.indicator,ha,source_zero_off r q U ha]
  have h : modeCount r U ∈ range (slotCount r.geometry.n + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (physical_leading r U ha).2.2.2)
  rw [sum_eq_single_of_mem _ h]
  · exact Set.indicator_of_mem (show U ∈ modeSector r (modeCount r U) from ⟨ha,rfl⟩) _
  · intro k _ hk
    exact Set.indicator_of_not_mem (fun e : U ∈ modeSector r k => hk e.2.symm) _

theorem full_sectors (h : Integrable (sourceDensity r q) (linkMeasure r.geometry.n)) :
    XuGap.actualU1SourceFunctional r q =
      ∑ k ∈ range (slotCount r.geometry.n + 1), byModes r q k := by
  let T := fun k => (modeSector r k).indicator (sourceDensity r q)
  have hi (k : ℕ) (_ : k ∈ range (slotCount r.geometry.n + 1)) :
      Integrable (T k) (linkMeasure r.geometry.n) := h.indicator (sector_measurable r k)
  rw [source_integral]
  have e := integral_finset_sum _ hi
  unfold T at e
  simp_rw [pointwise_sectors,integral_indicator (sector_measurable r _)] at e
  exact e

theorem source_sectors (h : InDomain r q) :
    XuGap.actualU1SourceFunctional r q =
      ∑ k ∈ range (slotCount r.geometry.n + 1), byModes r q k :=
  full_sectors r q (covered_integrable r q h)

theorem too_many_modes {k : ℕ} (hk : q.degree < k) : byModes r q k = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro U hU
  have e : q.degree < modeCount r U := by rw [hU.2]; exact hk
  have t : fieldWord U masslessTuning q.degree (q.rows U) = 0 :=
    (physical_leading r U hU.1).1 _ e (orderRows _)
  simp [sourceDensity,t]

theorem odd_sector {k : ℕ} (h : ¬ Even k) : byModes r q k = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro U hU
  exact False.elim (h (sector_even r hU).1)

theorem exact_sector (U : r.gaugeConfig) (h : U ∈ modeSector r q.degree) :
    sourceDensity r q U ≠ 0 ↔ seesModes r U (q.rows U) := by
  rw [sourceDensity,div_ne_zero_iff,mul_ne_zero_iff,Complex.ofReal_ne_zero,
    exact_saturation r U h.1 _ h.2]
  exact ⟨fun t => t.1.2,fun t => ⟨⟨h.1,t⟩,actual_partition_ne_zero r⟩⟩

#print axioms XuGap.OriginalMeasure.pointwise_sectors
#print axioms XuGap.OriginalMeasure.full_sectors
#print axioms XuGap.OriginalMeasure.source_sectors
#print axioms XuGap.OriginalMeasure.too_many_modes
#print axioms XuGap.OriginalMeasure.odd_sector
#print axioms XuGap.OriginalMeasure.exact_sector

end XuGap.OriginalMeasure
