import XuGap.TestedSource
import XuGap.BareFlags

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Joint flags with arbitrary continuous-representative scalar factors
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)
    (c : r.gaugeConfig → ℂ)

theorem tested_split (hq : InDomain r q) (hc : Covered r c)
    {ι : Type} (J : Finset ι) (E : ι → Set r.gaugeConfig) (S : Set r.gaugeConfig)
    (hs : MeasurableSet S) (he : ∀ i ∈ J, MeasurableSet (E i))
    (hp : ∀ U ∈ S, gaugeDensity r.beta U ≠ 0 → ∃! i, i ∈ J ∧ U ∈ E i) :
    tested r q c S = ∑ i ∈ J, tested r q c (S ∩ E i) := by
  let w := fun U => c U * sourceDensity r q U
  let T := fun i => (E i).indicator w
  have hi : Integrable w ((linkMeasure r.geometry.n).restrict S) :=
    tested_integrable r q c S hq hc
  have ht (i : ι) (h : i ∈ J) : Integrable (T i) ((linkMeasure r.geometry.n).restrict S) :=
    hi.indicator (he i h)
  unfold tested
  calc
    _ = ∫ U in S, ∑ i ∈ J, T i U ∂linkMeasure r.geometry.n := by
      apply setIntegral_congr_fun hs
      intro U hU
      by_cases ha : gaugeDensity r.beta U = 0
      · simp [T,w,Set.indicator,source_zero_off r q U ha]
      obtain ⟨i,⟨hi',h⟩,hu⟩ := hp U hU ha
      dsimp only
      rw [sum_eq_single_of_mem _ hi']
      · exact (Set.indicator_of_mem h w).symm
      · intro j hj hj'
        exact Set.indicator_of_not_mem (fun hj'' => hj' (hu j ⟨hj,hj''⟩)) _
    _ = _ := by
      rw [integral_finset_sum J ht]
      exact sum_congr rfl fun i h => setIntegral_indicator (he i h)

theorem tested_flags (hq : InDomain r q) (hc : Covered r c)
    {ι : Type} [Fintype ι] [DecidableEq ι] (flags : ι → Set r.gaugeConfig)
    (hm : ∀ i, MeasurableSet (flags i)) :
    tested r q c Set.univ =
      ∑ k ∈ range (slotCount r.geometry.n + 1),
        ∑ j ∈ Icc (-(k:ℤ)) k,
          ∑ p : ι → Bool, tested r q c (indexSector r k j ∩ patternSet r flags p) := by
  have d := tested_split r q c hq hc (range (slotCount r.geometry.n + 1)) (modeSector r)
    Set.univ MeasurableSet.univ (fun i _ => sector_measurable r i)
    (fun U _ ha => ⟨modeCount r U,⟨mem_range.mpr (Nat.lt_succ_of_le
      (physical_leading r U ha).2.2.2),ha,rfl⟩,fun i h => h.2.2.symm⟩)
  simp only [Set.univ_inter] at d
  rw [d]
  apply sum_congr rfl
  intro k _
  have b : ∀ U ∈ modeSector r k, gaugeDensity r.beta U ≠ 0 →
      ∃! j, j ∈ Icc (-(k:ℤ)) k ∧ U ∈ indexSector r k j := by
    intro U h ha
    have l := index_bound r U ha
    rw [h.2] at l
    exact ⟨indexValue r U,⟨mem_Icc.mpr (abs_le.mp l),h,rfl⟩,fun i e => e.2.2.symm⟩
  rw [tested_split r q c hq hc _ _ _ (sector_measurable r k)
    (fun j _ => index_measurable r k j) b]
  apply sum_congr rfl
  intro j _
  rw [show modeSector r k ∩ indexSector r k j = indexSector r k j from
    Set.inter_eq_right.mpr Set.inter_subset_left]
  exact tested_split r q c hq hc univ _ _ (index_measurable r k j)
    (fun p _ => pattern_measurable r flags hm p) (fun U _ _ => pattern_unique r flags U)

#print axioms XuGap.OriginalMeasure.tested_split
#print axioms XuGap.OriginalMeasure.tested_flags

end XuGap.OriginalMeasure
