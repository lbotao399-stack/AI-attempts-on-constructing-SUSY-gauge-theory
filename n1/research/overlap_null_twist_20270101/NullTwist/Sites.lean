import NullTwist.Quotient

/-! A coefficient perturbation which vanishes in the exterior algebra is invisible at each test and site, with no bound on its size. -/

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

variable (tr : Trajectory) (i N : ℕ) {F G : Fam}

def same (F G : Fam) : Prop := ∀ i N γ (U : Config (tr.size i N)) (x : Site (tr.size i N)),
  exterior _ (polyAt (tr.a N) U x (F i N γ)) = exterior _ (polyAt (tr.a N) U x (G i N γ))

theorem same_smear (h : same tr F G) (f : GoT.Test) (U : Config (tr.size i N)) :
    exterior _ (OneMap.smear tr i N F f U) = exterior _ (OneMap.smear tr i N G f U) := by
  simp only [OneMap.smear, map_sum, map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  let S := (F i N).support ∪ (G i N).support
  have e (H : Fam) (s : (H i N).support ⊆ S) :
      (H i N).sum (fun γ P => profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P) =
      ∑ γ ∈ S, profile γ f (tr.pos i N x) • polyAt (tr.a N) U x (H i N γ) :=
    Finsupp.sum_of_support_subset _ s _ (by intros; simp)
  rw [e F Finset.subset_union_left, e G Finset.subset_union_right]
  simp only [map_sum, map_smul,h i N _ U x]

theorem same_read (h : same tr F G) (f : GoT.Test) (U : Config (tr.size i N)) :
    exterior _ (read tr i N F f U) = exterior _ (read tr i N G f U) :=
  centered_congr (regulator tr i N) (same_smear tr i N h f) U

end NullTwist

#print axioms NullTwist.same_smear
#print axioms NullTwist.same_read
