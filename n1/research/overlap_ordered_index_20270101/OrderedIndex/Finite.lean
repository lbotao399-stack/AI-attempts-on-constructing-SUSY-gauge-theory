import OrderedIndex.Separate

/-! Finite identity in the native operator order. The correction terms have the same vacuum as the measured word. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open PairedWords
open LatticeDag.Split
namespace OrderedIndex

variable {tr : Trajectory} {R : Renormalization tr} {i N d k : ℕ} {δ : ℝ}
    {G : Set Label} {V : Fin k → Label} {z : Fin k → ℂ} {f : Fin k → GoT.Test}

def packet (V : Fin k → Label) (f : Fin k → GoT.Test) : Word :=
  List.ofFn fun j => (V j, f j)

theorem list_eq (R : Renormalization tr) (i N : ℕ) (V : Fin k → Label) (f : Fin k → GoT.Test) :
    smearList R i N (packet V f) = List.ofFn (fun j => R.smear i N (V j) (f j)) := by
  rw [smearList, packet, List.map_ofFn]
  rfl

theorem finite_test (hm : Matched R i N G) (h : Pure G z V) (hz : (∏ j, z j) = -1)
    (hd : 0 < δ) (hw : Inside tr i δ (packet V f)) (hp : (packet V f).Pairwise (Sep δ))
    (hs : Small tr N d δ) (hc : ∀ p ∈ packet V f, p.1 ∈ Label.dim d) :
    corrAO (atZero R) i N (packet V f) = remainder R i N (packet V f) := by
  rw [original_means R hd hw hp hs hc, remainder, observed, list_eq]
  exact eigen_read (regulator tr i N) _ z (fun j => good_smear R i N (V j) (f j))
    (hm.fields h f) hz

end OrderedIndex

#print axioms OrderedIndex.list_eq
#print axioms OrderedIndex.finite_test
