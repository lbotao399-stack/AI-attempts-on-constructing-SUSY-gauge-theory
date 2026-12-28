import XuGap.ParticleMoves

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Plus and minus slots of the original four-spin basis
-/

abbrev PairSlot (n : ℕ) := Site n × Fin 3

variable {n : ℕ}

def atSpin (x : PairSlot n) (s : Fin 4) : Test (Slot n) := unitRow (x.1,s,x.2)

theorem spin_dot (x y : PairSlot n) (s t : Fin 4) :
    atSpin x s ⬝ᵥ atSpin y t = if x = y ∧ s = t then 1 else 0 := by
  rw [atSpin,atSpin,unit_pairing]
  simp only [Prod.mk.injEq,Prod.ext_iff]
  split_ifs <;> first | rfl | tauto

theorem spin_real (x : PairSlot n) (s : Fin 4) :
    conjugated (atSpin x s) = atSpin x s := conjugated_unit _

theorem spin_unit (x : PairSlot n) (s : Fin 4) :
    atSpin x s ⬝ᵥ conjugated (atSpin x s) = 1 := by
  rw [spin_real,spin_dot,if_pos ⟨rfl,rfl⟩]

theorem spin0_J (x : PairSlot n) : atSpin x 0 ᵥ* Jslot n = atSpin x 1 := by
  funext i
  rw [atSpin,unitRow,Matrix.single_one_vecMul,Jslot,slot_entry,atSpin,unitRow,Pi.single_apply]
  change (if (x.1,(1:Fin 4),x.2) = i then 1 else 0) = _
  by_cases h : i = (x.1,1,x.2)
  · rw [if_pos h.symm,if_pos h]
  · rw [if_neg (Ne.symm h),if_neg h]

theorem row_scalar (v : Test (Slot n)) (M : Op n) (c : ℂ) :
    v ᵥ* (c • M) = c • (v ᵥ* M) := by
  funext i
  exact dotProduct_smul c v (fun j => M j i)

theorem spin_plus (x : PairSlot n) (s : Fin 4) (hs : s = 0 ∨ s = 1) :
    atSpin x s ᵥ* (posChir n)ᵀ = atSpin x s := by
  rw [pos_transpose,atSpin,posChir,upper,row_scalar,Matrix.vecMul_add,
    Matrix.vecMul_one,unit_chir]
  have t : spinGrade s = 1 := by rcases hs with rfl|rfl <;> rfl
  simp only [t]
  module

theorem spin_minus (x : PairSlot n) (s : Fin 4) (hs : s = 2 ∨ s = 3) :
    atSpin x s ᵥ* (1 - posChir n) = atSpin x s := by
  rw [atSpin,posChir,upper,Matrix.vecMul_sub,Matrix.vecMul_one,row_scalar,
    Matrix.vecMul_add,Matrix.vecMul_one,unit_chir]
  have t : spinGrade s = -1 := by rcases hs with rfl|rfl <;> rfl
  simp only [t]
  module

#print axioms XuGap.OriginalMeasure.Occupied.spin_dot
#print axioms XuGap.OriginalMeasure.Occupied.spin_real
#print axioms XuGap.OriginalMeasure.Occupied.spin_unit
#print axioms XuGap.OriginalMeasure.Occupied.spin0_J
#print axioms XuGap.OriginalMeasure.Occupied.row_scalar
#print axioms XuGap.OriginalMeasure.Occupied.spin_plus
#print axioms XuGap.OriginalMeasure.Occupied.spin_minus

end XuGap.OriginalMeasure.Occupied
