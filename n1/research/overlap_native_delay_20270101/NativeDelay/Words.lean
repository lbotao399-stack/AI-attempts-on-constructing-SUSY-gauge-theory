import NativeDelay.Common
import LatticeDag.Ordered.Large

/-! Agreement at a period carries entire finite alphabets with arbitrary test functions and word lengths. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit GoT
variable {D₀ D₁ : Renormalization (massless tr)}

abbrev Scalar := ℕ → ℕ → Label → Test → ℂ

def Common (D D' : Renormalization tr) : Prop :=
  ∀ᶠ i in atTop, ∀ v, ∀ᶠ N in atTop, D.ren i N v = D'.ren i N v

def Alphabet (D D' : Renormalization tr) : Prop :=
  ∀ S : Finset Label, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ v ∈ S, D.ren i N v = D'.ren i N v

theorem Kept.common (a : Kept r D E J) (c : Kept r D' E J)
    (e : After r E) : Common D D' :=
  (eventually_ge_atTop r).mono fun _ p => a.entry c e p

theorem Common.zero (e : Common D D') : Common (atZero D) (atZero D') := e

theorem Common.alphabet (e : Common D D') : Alphabet D D' := by
  intro S
  filter_upwards [e] with i p
  exact (eventually_all_finite S.finite_toSet).mpr fun v _ => p v

theorem word_equal {S : Finset Label} (a : ∀ v ∈ S, D.ren i N v = D'.ren i N v)
    {w : BoundsSplit.Word} (g : ∀ p ∈ w, p.1 ∈ S) (z : Scalar) :
    wordO D z i N w = wordO D' z i N w := by
  unfold wordO
  congr 1
  funext U
  congr 1
  apply List.map_congr_left
  intro p h
  dsimp only
  unfold Renormalization.smear
  rw [a _ (g _ h)]

theorem one_word (a : ∀ v, ∀ᶠ N in atTop, D.ren i N v = D'.ren i N v)
    (w : BoundsSplit.Word) : ∀ᶠ N in atTop, ∀ z, wordO D z i N w = wordO D' z i N w := by
  classical
  let S := (w.map Prod.fst).toFinset
  have m : ∀ᶠ N in atTop, ∀ v ∈ S, D.ren i N v = D'.ren i N v :=
    (eventually_all_finite S.finite_toSet).mpr fun v _ => a v
  filter_upwards [m] with N p
  exact word_equal p fun _ h => List.mem_toFinset.mpr (List.mem_map_of_mem h)

end NativeDelay

#print axioms NativeDelay.Kept.common
#print axioms NativeDelay.Common.zero
#print axioms NativeDelay.Common.alphabet
#print axioms NativeDelay.word_equal
#print axioms NativeDelay.one_word
