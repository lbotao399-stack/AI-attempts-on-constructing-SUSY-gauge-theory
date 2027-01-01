import NullTwist.Sites
import NullTwist.Vanishing

/-! The exterior kernel is invisible with arbitrary surrounding entries, including overlapping source histories. -/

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

variable {tr : Trajectory} {k : ℕ} {F G : Fin k → Fam}

theorem same_word (h : ∀ j, same tr (F j) (G j)) (i N : ℕ)
    (f : Fin k → GoT.Test) (U : Config (tr.size i N)) :
    exterior _ (word tr i N f F U) = exterior _ (word tr i N f G U) := by
  let p := (exterior (tr.size i N)).toRingHom.comp
    (Pi.evalRingHom (fun _ : Config (tr.size i N) => Obs (tr.size i N)) U)
  change p (word tr i N f F) = p (word tr i N f G)
  simp only [word,MultilinearMap.mkPiAlgebraFin_apply,map_list_prod,List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  exact same_read tr i N (h j) (f j) U

theorem same_moment (h : ∀ j, same tr (F j) (G j)) (i N : ℕ) (f : Fin k → GoT.Test) :
    moment tr i N f F = moment tr i N f G :=
  mean_congr (regulator tr i N) (same_word h i N f)

theorem invisible_slot {x : Fam} (h : same tr x 0) (A : Submodule ℂ Fam) :
    x ∈ radical tr A := by
  intro k f F j _ _
  have u : ∀ l, same tr (update F j x l) (update F j 0 l) := by
    intro l
    by_cases e : l = j
    · subst l; simpa using h
    · rw [update_of_ne e, update_of_ne e]
      exact fun _ _ _ _ _ => rfl
  refine small_zero.congr fun i N => Eq.symm ?_
  rw [same_moment u]
  exact (moment tr i N f).map_coord_zero j (update_self j 0 F)

end NullTwist

#print axioms NullTwist.same_word
#print axioms NullTwist.same_moment
#print axioms NullTwist.invisible_slot
