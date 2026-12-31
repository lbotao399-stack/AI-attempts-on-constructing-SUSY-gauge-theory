import OrderedIndex.WordCost
import OrderedIndex.Smear

/-! The measured lists use the zero-mass regulator, with the original labels, tests and derivative arrays. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
namespace OrderedIndex

variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)

def smearList (w : Word) : List (Insertion (tr.size i N)) :=
  w.map fun p => R.smear i N p.1 p.2

def observed (w : Word) : Insertion (tr.size i N) :=
  response (regulator tr i N) (smearList R i N w)

def remainder (w : Word) : ℂ :=
  bad (regulator tr i N) (observed R i N w)

theorem smear_regular (w : Word) : Regular (regulator tr i N) (smearList R i N w) := by
  intro A h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact good_smear R i N p.1 p.2

theorem observed_good (w : Word) : observed R i N w ∈ Good (tr.size i N) :=
  good_response _ (smear_regular R i N w)

theorem observed_cost (d : Mark → ℕ) (w : Word) (h : ∀ p ∈ w, p.1 ∈ Label.dim (d p))
    (U : Config (tr.size i N)) :
    observed R i N w U ∈ room (tr.size i N) (w.map d).sum :=
  response_cost (regulator tr i N) U (F := fun p : Mark => R.smear i N p.1 p.2)
    (fun p hp => smear_cost R i N (h p hp) p.2 U)

theorem observed_integrable (w : Word) :
    Integrable (exceptional (regulator tr i N) (observed R i N w)) (linkMeasure (tr.size i N)) :=
  exceptional_integrable _ (observed_good R i N w)

end OrderedIndex

#print axioms OrderedIndex.smear_regular
#print axioms OrderedIndex.observed_good
#print axioms OrderedIndex.observed_cost
#print axioms OrderedIndex.observed_integrable
