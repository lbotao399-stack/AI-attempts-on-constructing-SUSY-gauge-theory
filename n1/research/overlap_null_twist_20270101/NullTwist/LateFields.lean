import NullTwist.Tests

/-! The matching requirement can be imposed separately for each generator. It suffices that the difference vanish at each late cutoff, with thresholds allowed to depend on the generator. -/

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

theorem local_moment {k : ℕ} {i N : ℕ} {x : Fam} (h : x i N = 0)
    (f : Fin k → GoT.Test) (F : Fin k → Fam) (j : Fin k) :
    moment tr i N f (update F j x) = 0 := by
  have t : read tr i N x (f j) = read tr i N 0 (f j) := by
    have hx : OneMap.smear tr i N x (f j) = OneMap.smear tr i N 0 (f j) := by
      funext U
      unfold OneMap.smear
      rw [h]
      rfl
    exact congrArg (OrderedIndex.center (regulator tr i N)) hx
  rw [moment_eq,word,row_update,t,← row_update,← word,← moment_eq]
  exact (moment tr i N f).map_coord_zero j (update_self j 0 F)

theorem late_null (A : Submodule ℂ Fam) {x : Fam}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, x i N = 0) : x ∈ radical tr A := by
  intro k f F j _ _ ε hε
  filter_upwards [h] with i hi
  filter_upwards [hi] with N hn
  rwa [local_moment (tr := tr) hn,norm_zero]

theorem of_each (h : ∀ W ∈ G, Late R {W}) (A : Submodule ℂ Fam) : compatible R G A := by
  intro W w z hz
  apply late_null
  filter_upwards [h W w] with i hi
  filter_upwards [hi] with N hn
  rw [Pi.sub_apply,Pi.sub_apply,sub_eq_zero]
  ext γ
  exact hn W (mem_singleton _) _ hz γ

end NullTwist

#print axioms NullTwist.local_moment
#print axioms NullTwist.late_null
#print axioms NullTwist.of_each
