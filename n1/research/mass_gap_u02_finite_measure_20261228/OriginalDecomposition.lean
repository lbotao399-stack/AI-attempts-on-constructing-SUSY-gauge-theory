import XuGap.FiniteFlags
import XuGap.IndexSector

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Joint zero-mode, chiral index and measurable flag decomposition
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)

theorem mode_by_index (k : ℕ) (hi : Integrable (sourceDensity r q) (linkMeasure r.geometry.n)) :
    byModes r q k = ∑ j ∈ Icc (-(k:ℤ)) (k:ℤ), contribution r q (indexSector r k j) := by
  have split := contribution_split r q (Icc (-(k:ℤ)) k) (indexSector r k) (modeSector r k)
    (sector_measurable r k) (fun j _ => index_measurable r k j)
  have hp (U) (h : U ∈ modeSector r k) :
      ∃! j, j ∈ Icc (-(k:ℤ)) k ∧ U ∈ indexSector r k j := by
    refine ⟨indexValue r U,⟨mem_Icc.mpr (abs_le.mp ?_),h,rfl⟩,?_⟩
    · rw [← h.2]
      exact index_bound r U h.1
    · intro j hj; exact hj.2.2.symm
  have e (j) : modeSector r k ∩ indexSector r k j = indexSector r k j :=
    Set.inter_eq_right.mpr Set.inter_subset_left
  simpa only [e] using split hp hi

theorem all_original_flags {ι : Type} [Fintype ι] [DecidableEq ι] (flags : ι → Set r.gaugeConfig)
    (hm : ∀ i, MeasurableSet (flags i))
    (hi : Integrable (sourceDensity r q) (linkMeasure r.geometry.n)) :
    XuGap.actualU1SourceFunctional r q =
      ∑ k ∈ range (slotCount r.geometry.n + 1),
        ∑ j ∈ Icc (-(k:ℤ)) k,
          ∑ p : ι → Bool, contribution r q (indexSector r k j ∩ patternSet r flags p) := by
  rw [full_sectors r q hi]
  apply sum_congr rfl
  intro k _
  rw [mode_by_index r q k hi]
  apply sum_congr rfl
  intro j _
  exact all_flags r q _ (index_measurable r k j) flags hm hi

theorem native_flags {ι : Type} [Fintype ι] [DecidableEq ι] (flags : ι → Set r.gaugeConfig)
    (hm : ∀ i, MeasurableSet (flags i)) (h : InDomain r q) :
    XuGap.actualU1SourceFunctional r q =
      ∑ k ∈ range (slotCount r.geometry.n + 1),
        ∑ j ∈ Icc (-(k:ℤ)) k,
          ∑ p : ι → Bool, contribution r q (indexSector r k j ∩ patternSet r flags p) :=
  all_original_flags r q flags hm (covered_integrable r q h)

theorem contribution_contact (S : Set r.gaugeConfig) (u g : r.gaugeConfig → r.slots → ℂ) :
    contribution r (insertEquation r q u g) S =
      ∫ U in S, (eqDual r (g U) ⬝ᵥ u U) * sourceDensity r q U -
        ∑ j, (eqDual r (g U) ⬝ᵥ q.rows U j) * sourceDensity r (replaceSource r q u j) U
        ∂linkMeasure r.geometry.n :=
  integral_congr_ae (Filter.Eventually.of_forall (source_contact r q u g))

#print axioms XuGap.OriginalMeasure.mode_by_index
#print axioms XuGap.OriginalMeasure.all_original_flags
#print axioms XuGap.OriginalMeasure.native_flags
#print axioms XuGap.OriginalMeasure.contribution_contact

end XuGap.OriginalMeasure
