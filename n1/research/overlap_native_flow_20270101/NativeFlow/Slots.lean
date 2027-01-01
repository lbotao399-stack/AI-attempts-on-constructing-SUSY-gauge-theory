import NativeFlow.Directions

/-! Each terminal column is a lattice polynomial on its own homogeneous space. Packing is only needed up to the common reading order. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {d n m : ℕ}
abbrev Terminal := ∀ n, LevelFlow.Field n →ₗ[ℂ] Raw
variable {F : Terminal}

def pack (F : Terminal) (d : ℕ) : Label →ₗ[ℂ] Raw :=
  ∑ j ∈ Finset.range (d+1), (F j).comp (send j)

theorem send_same (v : Field n) : send n (takeLabel n v) = v := by
  apply (Space n).subtype_injective
  exact homogeneous n v

theorem send_other (e : n ≠ m) (v : Field n) : send m (takeLabel n v) = 0 := by
  apply (Space m).subtype_injective
  change WeightTurn.part m (takeLabel n v) = 0
  rw [← show WeightTurn.part n (takeLabel n v) = takeLabel n v from homogeneous n v,
    WeightTurn.part_part,if_neg e]

theorem packet (F : Terminal) (h : n ≤ d) (v : Field n) :
    pack F d (takeLabel n v) = F n v := by
  rw [pack,LinearMap.sum_apply,Finset.sum_eq_single n]
  · rw [LinearMap.comp_apply,send_same]
  · intro j _ e
    rw [LinearMap.comp_apply,send_other (Ne.symm e),map_zero]
  · exact fun e => False.elim (e (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))

theorem collect_at (F : Terminal) (x : Rows Field Unit d) (γ : List (Fin 4)) :
    emit (pack F d) d x γ =
      ∑ j : Index Unit d, if γ = directions j then F (field j) (x j) else 0 := by
  rw [emit_at]
  exact Finset.sum_congr rfl fun j _ => by rw [packet F (small j)]

def degreeTest (F : Terminal) (d : ℕ) : Prop :=
  ∀ n, 0 < n → n ≤ d → ∀ v, F n v ∈ LatticeGap.polyDim n

def spinTest (F : Terminal) (d : ℕ) : Prop :=
  ∀ n, 0 < n → n ≤ d → ∀ v, F n (quarter n v) = rawQuarter (F n v)

theorem class_test {J : Label →ₗ[ℂ] Raw} (h : WeightTurn.Lift J) (d : ℕ) :
    degreeTest (fun n => J.comp (takeLabel n)) d ∧ spinTest (fun n => J.comp (takeLabel n)) d := by
  exact ⟨fun n _ _ v => h.filtered n _ (homogeneous n v).mem,
    fun n _ _ v => LevelFlow.physical h n v⟩

end NativeFlow

#print axioms NativeFlow.send_same
#print axioms NativeFlow.send_other
#print axioms NativeFlow.packet
#print axioms NativeFlow.collect_at
#print axioms NativeFlow.class_test
