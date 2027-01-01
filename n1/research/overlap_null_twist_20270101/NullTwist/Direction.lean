import NullTwist.Size
import NullTwist.Kernel

/-! The direction has charge zero and disappears under exterior evaluation on every configuration. The parity of the selected label is even. -/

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

variable (tr : Trajectory)

theorem perturb_turn : familyQuarter (perturb tr) = perturb tr := by
  funext i N
  ext γ
  rw [family_at]
  by_cases h : γ = []
  · subst γ
    rw [perturb]
    split <;> simp [invisible_quarter]
  · simp [perturb, apply_ite (fun p : List (Fin 4) →₀ Raw => p γ),
      Finsupp.single_eq_of_ne (Ne.symm h)]

theorem perturb_parity : fpar (perturb tr) = perturb tr := by
  rw [← family_square,perturb_turn,perturb_turn]

theorem at_scale (i N : ℕ) (γ : List (Fin 4)) (U : Config (tr.size i N))
    (x : Site (tr.size i N)) :
    exterior _ (polyAt (tr.a N) U x (perturb tr i N γ)) = 0 := by
  rw [perturb]
  split
  · by_cases e : γ = []
    · subst γ
      rw [Finsupp.single_eq_same,at_site]
    · rw [Finsupp.single_eq_of_ne (Ne.symm e),map_zero,map_zero]
  · simp

theorem unchanged (F : Fam) (z : ℂ) :
    same tr (F + z • perturb tr) F := by
  intro i N γ U x
  change OrderedIndex.exterior _ (polyAt (tr.a N) U x (F i N γ + z • perturb tr i N γ)) = _
  rw [map_add,map_add,map_smul,map_smul,at_scale,smul_zero,add_zero]

theorem perturb_null (A : Submodule ℂ Fam) : perturb tr ∈ radical tr A := by
  apply invisible_slot
  intro i N γ U x
  rw [at_scale]
  simp

end NullTwist

#print axioms NullTwist.perturb_turn
#print axioms NullTwist.perturb_parity
#print axioms NullTwist.at_scale
#print axioms NullTwist.unchanged
#print axioms NullTwist.perturb_null
