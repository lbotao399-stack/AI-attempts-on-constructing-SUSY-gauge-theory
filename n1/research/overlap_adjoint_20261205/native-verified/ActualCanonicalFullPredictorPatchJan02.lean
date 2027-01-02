import ActualFirstVariableBox432
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-! Fixed complete lifted patch for the allowed November §7.1
centered side ((2J+6)L rounded upward to odd). The existing actual
J-fold offset choices remain numbered even when two have one member.
This constructs the canonical flat stationary reference geometry; it does
not equate an arbitrary measured protected record with that geometry. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

def canonicalPatchHalf (L J : ℕ) : ℕ := (J + 3) * L
def canonicalPatchSide (L J : ℕ) : ℕ := 2 * canonicalPatchHalf L J + 1
abbrev CanonicalPatchSlot (L J : ℕ) := Fin 4 → Fin (canonicalPatchSide L J)

def canonicalPatchLift (L J : ℕ) (x : CanonicalPatchSlot L J) :
    Fin 4 → ℤ :=
  fun i => ((x i).val : ℤ) - (canonicalPatchHalf L J : ℤ)

def canonicalPatchRoot (L J : ℕ) : CanonicalPatchSlot L J :=
  fun _ => ⟨canonicalPatchHalf L J, by unfold canonicalPatchSide; omega⟩

theorem canonicalPatchRoot_lift (L J : ℕ) :
    canonicalPatchLift L J (canonicalPatchRoot L J) = 0 := by
  funext i
  simp [canonicalPatchLift, canonicalPatchRoot]

theorem canonicalPatchLift_injective (L J : ℕ) :
    Function.Injective (canonicalPatchLift L J) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  simp only [canonicalPatchLift] at hi
  omega

theorem canonicalPatchLift_bounds (L J : ℕ)
    (x : CanonicalPatchSlot L J) (i : Fin 4) :
    -(canonicalPatchHalf L J : ℤ) ≤ canonicalPatchLift L J x i ∧
    canonicalPatchLift L J x i ≤ (canonicalPatchHalf L J : ℤ) := by
  have h := (x i).isLt
  unfold canonicalPatchSide at h
  unfold canonicalPatchLift
  omega

theorem actualFirstVariableOffset_coarseBound (L J : ℕ)
    (d : ActualFirstVariableOffsetChoice L J) (i : Fin 4) :
    -((J * L : ℕ) : ℤ) ≤ actualFirstVariableOffset L J d i ∧
    actualFirstVariableOffset L J d i ≤ ((J * L : ℕ) : ℤ) := by
  have bound (j : Fin J) :
      -(L : ℤ) ≤ (((d j i).val : ℤ) - (((L-1)/2 : ℕ) : ℤ)) ∧
      (((d j i).val : ℤ) - (((L-1)/2 : ℕ) : ℤ)) ≤ (L : ℤ) := by
    have hd := (d j i).isLt
    have hh : (L-1)/2 ≤ L := by omega
    omega
  constructor
  · unfold actualFirstVariableOffset
    calc
      -((J*L:ℕ):ℤ) = ∑ j : Fin J, -(L:ℤ) := by
        simp [Int.natCast_mul]
      _ ≤ ∑ j : Fin J, (((d j i).val : ℤ)-(((L-1)/2:ℕ):ℤ)) :=
        Finset.sum_le_sum (fun j _ => (bound j).1)
  · unfold actualFirstVariableOffset
    calc
      ∑ j : Fin J, (((d j i).val : ℤ)-(((L-1)/2:ℕ):ℤ)) ≤
          ∑ j : Fin J, (L:ℤ) :=
        Finset.sum_le_sum (fun j _ => (bound j).2)
      _ = ((J*L:ℕ):ℤ) := by simp [Int.natCast_mul]

theorem canonicalPatchOffset_bounds (L J : ℕ)
    (d : ActualFirstVariableOffsetChoice L J) (i : Fin 4) :
    -(canonicalPatchHalf L J : ℤ) ≤ actualFirstVariableOffset L J d i ∧
    actualFirstVariableOffset L J d i ≤ (canonicalPatchHalf L J : ℤ) := by
  have h := actualFirstVariableOffset_coarseBound L J d i
  have hu : J*L ≤ canonicalPatchHalf L J := by
    unfold canonicalPatchHalf
    exact Nat.mul_le_mul_right L (by omega)
  omega

def canonicalPatchFromLift (L J : ℕ) (v : Fin 4 → ℤ)
    (hv : ∀ i, -(canonicalPatchHalf L J : ℤ) ≤ v i ∧
      v i ≤ (canonicalPatchHalf L J : ℤ)) : CanonicalPatchSlot L J :=
  fun i => ⟨Int.toNat ((canonicalPatchHalf L J : ℤ) + v i), by
    have h := hv i
    unfold canonicalPatchSide
    omega⟩

theorem canonicalPatchFromLift_lift (L J : ℕ) (v : Fin 4 → ℤ)
    (hv : ∀ i, -(canonicalPatchHalf L J : ℤ) ≤ v i ∧
      v i ≤ (canonicalPatchHalf L J : ℤ)) :
    canonicalPatchLift L J (canonicalPatchFromLift L J v hv) = v := by
  funext i
  have h := hv i
  unfold canonicalPatchLift canonicalPatchFromLift
  simp only
  rw [Int.toNat_of_nonneg (by omega)]
  omega

def canonicalPatchMember (L J : ℕ)
    (d : ActualFirstVariableOffsetChoice L J) : CanonicalPatchSlot L J :=
  canonicalPatchFromLift L J (actualFirstVariableOffset L J d)
    (canonicalPatchOffset_bounds L J d)

theorem canonicalPatchMember_lift (L J : ℕ)
    (d : ActualFirstVariableOffsetChoice L J) :
    canonicalPatchLift L J (canonicalPatchMember L J d) =
      actualFirstVariableOffset L J d :=
  canonicalPatchFromLift_lift L J _ _

theorem canonicalPatch_card (L J : ℕ) :
    Fintype.card (CanonicalPatchSlot L J) = canonicalPatchSide L J ^ 4 := by
  simp [CanonicalPatchSlot,Fintype.card_fun]

def canonicalPatchSite (N L J : ℕ) (root : Fin 4 → ZMod N)
    (x : CanonicalPatchSlot L J) : Fin 4 → ZMod N :=
  fun i => root i + (canonicalPatchLift L J x i : ZMod N)

theorem canonicalPatchSite_injective (N L J : ℕ) [NeZero N]
    (root : Fin 4 → ZMod N) (hn : canonicalPatchSide L J ≤ N) :
    Function.Injective (canonicalPatchSite N L J root) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi : (canonicalPatchLift L J x i : ZMod N) =
      (canonicalPatchLift L J y i : ZMod N) :=
    add_left_cancel (congrFun h i)
  have hs : ((x i).val : ZMod N) - (canonicalPatchHalf L J : ZMod N) =
      ((y i).val : ZMod N) - (canonicalPatchHalf L J : ZMod N) := by
    simpa [canonicalPatchLift,Int.cast_sub,Int.cast_natCast] using hi
  have hs' : ((x i).val : ZMod N) = ((y i).val : ZMod N) := by
    simpa using congrArg (fun u : ZMod N => u + (canonicalPatchHalf L J : ZMod N)) hs
  have hx : (x i).val < N := lt_of_lt_of_le (x i).isLt hn
  have hy : (y i).val < N := lt_of_lt_of_le (y i).isLt hn
  have hv := congrArg ZMod.val hs'
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at hv
  exact hv

end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.canonicalPatchRoot_lift
#print axioms Step17Source.Occupied.Marked.canonicalPatchLift_injective
#print axioms Step17Source.Occupied.Marked.canonicalPatchLift_bounds
#print axioms Step17Source.Occupied.Marked.actualFirstVariableOffset_coarseBound
#print axioms Step17Source.Occupied.Marked.canonicalPatchFromLift_lift
#print axioms Step17Source.Occupied.Marked.canonicalPatchMember_lift
#print axioms Step17Source.Occupied.Marked.canonicalPatch_card
#print axioms Step17Source.Occupied.Marked.canonicalPatchSite_injective
