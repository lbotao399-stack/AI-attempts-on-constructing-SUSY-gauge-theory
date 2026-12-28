import XuGap.SectorSum

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Superimposing finite measurable flags on the original Haar integral

Each leaf has the original denominator, even on a vacuum-null event.
Neither independence nor positive probability of a leaf is required.
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator) (q : XuGap.ActualU1FiniteSourceRequest r)

def contribution (S : Set r.gaugeConfig) : ℂ :=
  ∫ U in S, sourceDensity r q U ∂linkMeasure r.geometry.n

theorem contribution_split {ι : Type} (J : Finset ι) (E : ι → Set r.gaugeConfig)
    (S : Set r.gaugeConfig) (hS : MeasurableSet S) (hE : ∀ i ∈ J, MeasurableSet (E i))
    (hp : ∀ U ∈ S, ∃! i, i ∈ J ∧ U ∈ E i)
    (hi : Integrable (sourceDensity r q) (linkMeasure r.geometry.n)) :
    contribution r q S = ∑ i ∈ J, contribution r q (S ∩ E i) := by
  let T := fun i => (E i).indicator (sourceDensity r q)
  have ht (i : ι) (h : i ∈ J) :
      Integrable (T i) ((linkMeasure r.geometry.n).restrict S) :=
    (hi.indicator (hE _ h)).integrableOn
  unfold contribution
  calc
    _ = ∫ U in S, ∑ i ∈ J, T i U ∂linkMeasure r.geometry.n := by
      apply setIntegral_congr_fun hS
      intro U hU
      obtain ⟨i,⟨hi,h⟩,hu⟩ := hp U hU
      dsimp only
      rw [sum_eq_single_of_mem _ hi]
      · exact (Set.indicator_of_mem h _).symm
      · intro j hj he
        exact Set.indicator_of_not_mem (fun e => he (hu j ⟨hj,e⟩)) _
    _ = _ := by
      rw [integral_finset_sum J ht]
      apply sum_congr rfl
      intro i h
      exact setIntegral_indicator (hE i h)

variable {ι : Type} [Fintype ι]

def patternSet (flags : ι → Set r.gaugeConfig) (p : ι → Bool) :=
  {U : r.gaugeConfig | ∀ i, U ∈ flags i ↔ p i = true}

theorem pattern_measurable (flags : ι → Set r.gaugeConfig)
    (hm : ∀ i, MeasurableSet (flags i)) (p : ι → Bool) :
    MeasurableSet (patternSet r flags p) := by
  have t : patternSet r flags p = ⋂ i, if p i then flags i else (flags i)ᶜ := by
    ext U
    rw [patternSet,Set.mem_setOf_eq,Set.mem_iInter]
    apply forall_congr'
    intro i
    cases p i <;> simp
  rw [t]
  apply MeasurableSet.iInter
  intro i
  split
  · exact hm _
  · exact (hm _).compl

variable [DecidableEq ι]

theorem pattern_unique (flags : ι → Set r.gaugeConfig) (U : r.gaugeConfig) :
    ∃! p : ι → Bool, p ∈ univ ∧ U ∈ patternSet r flags p := by
  classical
  refine ⟨fun i => decide (U ∈ flags i),⟨mem_univ _,fun _ => by simp⟩,?_⟩
  intro p hp
  funext i
  have t := hp.2 i
  by_cases h : U ∈ flags i
  · simpa [h] using t.mp h
  · simp [h,Bool.eq_false_iff.mpr (mt t.mpr h)]

theorem all_flags (S : Set r.gaugeConfig) (hS : MeasurableSet S)
    (flags : ι → Set r.gaugeConfig) (hm : ∀ i, MeasurableSet (flags i))
    (hi : Integrable (sourceDensity r q) (linkMeasure r.geometry.n)) :
    contribution r q S =
      ∑ p : ι → Bool, contribution r q (S ∩ patternSet r flags p) :=
  contribution_split r q univ _ S hS (fun p _ => pattern_measurable r flags hm p)
    (fun U _ => pattern_unique r flags U) hi

#print axioms XuGap.OriginalMeasure.contribution_split
#print axioms XuGap.OriginalMeasure.pattern_measurable
#print axioms XuGap.OriginalMeasure.pattern_unique
#print axioms XuGap.OriginalMeasure.all_flags

end XuGap.OriginalMeasure
