import NullTwist.Array

/-! The separated zero class is tested in each slot against the same ambient family. The inserted family can lie outside it. -/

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

variable (tr : Trajectory) (A : Submodule ℂ Fam)

theorem small_zero : Tiny (fun _ _ => 0) :=
  fun _ h => Eventually.of_forall fun _ => Eventually.of_forall fun _ => by rwa [norm_zero]

def radical : Submodule ℂ Fam where
  carrier := {x | ∀ (k : ℕ) (f : Fin k → GoT.Test) (G : Fin k → Fam) (j : Fin k),
    Sp f → (∀ l, G l ∈ A) → Tiny fun i N => moment tr i N f (update G j x)}
  zero_mem' := by
    intro k f G j _ _
    exact small_zero.congr fun i N => ((moment tr i N f).map_coord_zero j (update_self j 0 G)).symm
  add_mem' := by
    intro x y hx hy k f G j hf g
    refine ((hx k f G j hf g).add (hy k f G j hf g)).congr fun i N => ?_
    rw [MultilinearMap.map_update_add]
  smul_mem' := by
    intro c x hx k f G j hf g
    refine (Split.Tiny.smul (hx k f G j hf g) c).congr fun i N => ?_
    rw [MultilinearMap.map_update_smul]
    rfl

theorem test {x : Fam} (h : x ∈ radical tr A) {k : ℕ} {f : Fin k → GoT.Test}
    {G : Fin k → Fam} (j : Fin k) (hf : Sp f) (g : ∀ l, G l ∈ A) :
    Tiny fun i N => moment tr i N f (update G j x) :=
  h k f G j hf g

theorem smaller {B : Submodule ℂ Fam} (h : B ≤ A) :
    radical tr A ≤ radical tr B :=
  fun _ hx k f G j hf g => hx k f G j hf (fun l => h (g l))

end NullTwist

#print axioms NullTwist.small_zero
#print axioms NullTwist.test
#print axioms NullTwist.smaller
