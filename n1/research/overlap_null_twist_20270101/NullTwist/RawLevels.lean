import NullTwist.Patch
import NullTwist.Average

/-! The dimension test gives a single late rectangle for each filtration level. The cutoff bound may depend on the period, and the period bound may depend on the level. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable {tr : Trajectory} {R S : Renormalization tr} {G : Set Label}

theorem raw_on_level (h : ∀ V, eventuallyRaw (fam S V) (fam R V)) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V ∈ Label.dim n, S.ren i N V = R.ren i N V := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ (Label.dim n))
  have a : ∀ᶠ i in atTop, ∀ v : ↥s, ∀ᶠ N in atTop, S.ren i N v.val = R.ren i N v.val :=
    eventually_all.mpr fun v => h v.val
  filter_upwards [a] with i b
  filter_upwards [eventually_all.mpr b] with N c
  have d : Label.dim n ≤ LinearMap.ker (S.ren i N - R.ren i N) := by
    rw [← hs]
    exact Submodule.span_le.mpr fun v hv => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (c ⟨v,hv⟩))
  exact fun V hv => sub_eq_zero.mp (LinearMap.mem_ker.mp (d hv))

def onLevels (S : Renormalization tr) : Prop :=
  ∀ n : ℕ, Late S (Label.dim n : Set Label)

theorem to_levels (h : ∀ V, eventuallyRaw (fam S V) (fam R V)) (r : Aligned R) :
    onLevels S := by
  intro n
  filter_upwards [raw_on_level h n] with i hi
  filter_upwards [hi] with N hn
  intro V hv c hc γ
  rw [hn _ (project_dim n c hv)]
  exact r.matched i N (Label.dim n) V hv c hc γ

theorem onLevels.each (h : onLevels S) (G : Set Label) : ∀ W ∈ G, Late S {W} := by
  intro W _
  obtain ⟨n,hn⟩ := exists_dim W
  filter_upwards [h n] with i hi
  filter_upwards [hi] with N hN
  rintro V v
  rw [mem_singleton_iff.mp v]
  exact hN W hn

theorem from_each (h : ∀ W ∈ G, Late S {W}) : onSeeds S G (tails tr) := by
  intro W hw z hz
  filter_upwards [h W hw] with i a
  filter_upwards [a] with N b
  intro γ U x
  have p := b W (mem_singleton _) z hz γ
  have q : familyQuarter (fam S (project z W)) i N γ =
      z • fam S (project z W) i N γ := p
  simp only [Pi.sub_apply,Finsupp.sub_apply,Pi.smul_apply,Finsupp.smul_apply,
    q,sub_self,map_zero]

end NullTwist

#print axioms NullTwist.raw_on_level
#print axioms NullTwist.to_levels
#print axioms NullTwist.onLevels.each
#print axioms NullTwist.from_each
