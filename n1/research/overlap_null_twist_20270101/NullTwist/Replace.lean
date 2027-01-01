import NullTwist.Vanishing

/-! A replacement at one slot is tested against the original family of spectators. A finite hybrid uses the same tests at every step. -/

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

variable {tr : Trajectory} {k : ℕ} {f : Fin k → GoT.Test}
    {A : Submodule ℂ Fam} {F G : Fin k → Fam}

theorem replace_one (hf : Sp f) (a : ∀ l, G l ∈ A) (j : Fin k)
    {x : Fam} (e : x - G j ∈ radical tr A) :
    Tiny fun i N => moment tr i N f (update G j x) - moment tr i N f G := by
  refine (test tr A e j hf a).congr fun i N => ?_
  rw [sub_eq_add_neg, MultilinearMap.map_update_add, ← neg_one_smul ℂ (G j),
     MultilinearMap.map_update_smul, update_eq_self,neg_one_smul,sub_eq_add_neg]

theorem replace_slots (hf : Sp f) (a : ∀ l, F l ∈ A) (b : ∀ l, G l ∈ A)
    (e : ∀ j, F j - G j ∈ radical tr A) (s : Finset (Fin k)) :
    Tiny fun i N =>
      moment tr i N f (fun j => if j ∈ s then F j else G j) - moment tr i N f G := by
  induction s using Finset.induction_on with
  | empty => simpa using small_zero
  | @insert j s hj ih =>
    let H := fun l => if l ∈ s then F l else G l
    have m : ∀ l, H l ∈ A := by
      intro l
      unfold H
      split
      · exact a l
      · exact b l
    have E : F j - H j ∈ radical tr A := by simpa [H,hj] using e j
    have U : (fun l => if l ∈ insert j s then F l else G l) = update H j (F j) := by
      funext l
      by_cases h : l = j
      · subst l; simp
      · simp [h,H,update_of_ne h]
    refine ((replace_one hf m j E).add ih).congr fun i N => ?_
    rw [U]
    exact sub_add_sub_cancel _ _ _

theorem replace_all (hf : Sp f) (a : ∀ l, F l ∈ A) (b : ∀ l, G l ∈ A)
    (e : ∀ j, F j - G j ∈ radical tr A) :
    Tiny fun i N => moment tr i N f F - moment tr i N f G := by
  simpa using replace_slots hf a b e Finset.univ

end NullTwist

#print axioms NullTwist.replace_one
#print axioms NullTwist.replace_slots
#print axioms NullTwist.replace_all
