import XuGap.WardContactLetters
import XuGap.WardSeaOrder

/-!
# Reading in the written order using right multiplication

The imaginary factor cancels reversal on every even word. The
odd case is handled by the actual odd-degree zero theorem.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.WardContact

variable {n : ℕ}

def delta (j : Slot n) : Test (Slot n) := fun i => if i = j then 1 else 0

theorem expand_row (f : Test (Slot n)) : ∑ i, f i • delta i = f := by
  ext j
  simp [Finset.sum_apply,delta]

def insert (n : ℕ) : Test (Slot n) →ₗ[ℂ] Acting (Slot n) :=
  Complex.I • (raw (I := Slot n))

def action (n : ℕ) : LatticeGap.Obs n →ₐ[ℂ] Acting (Slot n) :=
  FreeAlgebra.lift ℂ (fun i => insert n (delta i))

theorem action_letter (i : Slot n) :
    action n (FreeAlgebra.ι ℂ i) = insert n (delta i) := by
  rw [action,FreeAlgebra.lift_ι_apply]

theorem action_row (f : Test (Slot n)) :
    action n (LatticeGap.row f) = insert n f := by
  rw [LatticeGap.row,map_sum]
  conv_rhs => rw [← expand_row f,map_sum]
  simp only [map_smul,action_letter]

def acting (n : ℕ) : LatticeGap.Obs n →ₗ[ℂ] Bra (Slot n) where
  toFun P := action n P 1
  map_add' P Q := by rw [map_add]; rfl
  map_smul' c P := by rw [map_smul]; rfl

theorem acting_word (l : List (Slot n)) :
    acting n (letters l) = Complex.I ^ l.length •
      XuGap.Measured.packet raw (fun _ _ => (0:ℂ)) (l.map delta) 1 := by
  induction l with
  | nil =>
    change action n (letters []) 1 = _
    rw [letters,List.map_nil,List.prod_nil,map_one (action n),List.length_nil,pow_zero,one_smul,
      List.map_nil,XuGap.Measured.packet_empty]
    rfl
  | cons i l ih =>
    change action n (FreeAlgebra.ι ℂ i * letters l) 1 = _
    rw [map_mul,action_letter,Module.End.mul_apply]
    change insert n (delta i) (acting n (letters l)) = _
    rw [ih,List.map_cons,XuGap.Measured.packet_cons]
    simp only [XuGap.Measured.mark_positions,mul_zero,zero_smul,Finset.sum_const_zero,
      add_zero,List.length_cons,insert,LinearMap.smul_apply,map_smul,smul_smul,pow_succ]

#print axioms XuGap.WardContact.delta
#print axioms XuGap.WardContact.expand_row
#print axioms XuGap.WardContact.insert
#print axioms XuGap.WardContact.action
#print axioms XuGap.WardContact.action_letter
#print axioms XuGap.WardContact.action_row
#print axioms XuGap.WardContact.acting
#print axioms XuGap.WardContact.acting_word

end XuGap.WardContact
