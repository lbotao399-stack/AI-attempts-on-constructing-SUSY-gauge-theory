import NullTwist.Criterion

/-! For the literal test on one fixed map, passing separately on any spanning collection already gives uniform matching up to each prescribed dimension. A single onset over unbounded dimensions is never used. -/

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

variable {tr : Trajectory} {R : Renormalization tr} {G : Set Label}

def eventualZero : Submodule ℂ Fam where
  carrier := {F | ∀ᶠ i in atTop, ∀ᶠ N in atTop, F i N = 0}
  zero_mem' := Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
  add_mem' := by
    intro F G h k
    filter_upwards [h,k] with i f g
    filter_upwards [f,g] with N a b
    simp only [Pi.add_apply,a,b,add_zero]
  smul_mem' := by
    intro c F h
    filter_upwards [h] with i f
    filter_upwards [f] with N a
    simp only [Pi.smul_apply,a,smul_zero]

theorem stable_zero : Stable eventualZero := by
  intro F h
  filter_upwards [h] with i a
  filter_upwards [a] with N b
  ext γ
  rw [family_at,b,Finsupp.zero_apply,map_zero]

theorem raw_test (h : ∀ W ∈ G, Late R {W}) : onSeeds R G eventualZero := by
  intro W w z hz
  filter_upwards [h W w] with i hi
  filter_upwards [hi] with N hn
  rw [Pi.sub_apply,Pi.sub_apply,sub_eq_zero]
  ext γ
  exact hn W (mem_singleton _) _ hz γ

theorem uniform (h : ∀ W ∈ G, Late R {W}) (g : Submodule.span ℂ G = ⊤) :
    onLevels R := by
  apply to_levels _ (aligned_project R)
  intro V
  have w := (average_modulo stable_zero g).mp (raw_test h) V
  filter_upwards [w] with i hi
  filter_upwards [hi] with N hn
  rw [Pi.sub_apply,Pi.sub_apply,sub_eq_zero] at hn
  exact hn.symm

theorem literal_iff (g : Submodule.span ℂ G = ⊤) :
    (∀ W ∈ G, Late R {W}) ↔ onLevels R :=
  ⟨fun h => uniform h g,fun h => h.each G⟩

end NullTwist

#print axioms NullTwist.stable_zero
#print axioms NullTwist.raw_test
#print axioms NullTwist.uniform
#print axioms NullTwist.literal_iff
