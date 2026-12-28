import XuGap.ChiralSplit
import XuGap.FockWords

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Return from the reference coordinate chart to physical particles

X = P₋ a + P₊ J a† and Y = P₋ a† + P₊ J a use the full
quaternionic spin matrix and the original physical slot order.
-/

variable {n : ℕ}

def backward (L R : Column (Slot n)) : Column (Slot n) :=
  L.comp (negChir n).vecMulLinear - R.comp (posJ n).vecMulLinear

theorem backward_apply (L R : Column (Slot n)) (f : Test (Slot n)) :
    backward L R f = L (f ᵥ* negChir n) - R (f ᵥ* posJ n) := rfl

theorem resolution (L : Column (Slot n)) (f : Test (Slot n)) :
    L (f ᵥ* negChir n) + L (f ᵥ* posChir n) = L f := by
  rw [← map_add,← Matrix.vecMul_add,negChir,sub_add_cancel,Matrix.vecMul_one]

theorem backward_cancel (L R : Column (Slot n)) (f : Test (Slot n)) :
    backward L R (f ᵥ* negChir n) + backward R L (f ᵥ* posJ n) = L f := by
  simp only [backward_apply,Matrix.vecMul_vecMul,neg_quat.sq,neg_posJ,posJ_neg,posJ_sq,
    Matrix.vecMul_zero,map_zero,sub_zero,Matrix.vecMul_neg,map_neg,zero_sub,neg_neg]
  exact resolution L f

def destroy (n : ℕ) : Column (Slot n) := backward (slotX n) (slotY n)
def create (n : ℕ) : Column (Slot n) := backward (slotY n) (slotX n)

theorem x_particles (f : Test (Slot n)) :
    slotX n f = destroy n (f ᵥ* negChir n) + create n (f ᵥ* posJ n) :=
  (backward_cancel _ _ _).symm

theorem y_particles (f : Test (Slot n)) :
    slotY n f = create n (f ᵥ* negChir n) + destroy n (f ᵥ* posJ n) :=
  (backward_cancel _ _ _).symm

theorem J_posJ : Jslot n * posJ n = -posChir n := by
  rw [posJ,pos_J,← mul_assoc,Jslot_sq,neg_mul,one_mul]

theorem J_minus : Jslot n * negChir n - posJ n = charge := by
  rw [posJ,pos_J,← mul_sub,charge_factor,chir_blocks]
  change Jslot n * _ = -Jslot n * _
  rw [neg_mul,← mul_neg,neg_sub]

theorem column_particles (f : Test (Slot n)) :
    originalColumn n f = destroy n f + create n (f ᵥ* Jslot n) := by
  rw [column_formula,← J_minus,Matrix.vecMul_sub,map_sub,destroy,create,backward_apply,
    backward_apply,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,J_posJ,
    Matrix.vecMul_neg,map_neg,sub_neg_eq_add,← resolution (slotX n) f]
  abel

#print axioms XuGap.OriginalMeasure.Occupied.backward_apply
#print axioms XuGap.OriginalMeasure.Occupied.resolution
#print axioms XuGap.OriginalMeasure.Occupied.backward_cancel
#print axioms XuGap.OriginalMeasure.Occupied.x_particles
#print axioms XuGap.OriginalMeasure.Occupied.y_particles
#print axioms XuGap.OriginalMeasure.Occupied.J_posJ
#print axioms XuGap.OriginalMeasure.Occupied.J_minus
#print axioms XuGap.OriginalMeasure.Occupied.column_particles

end XuGap.OriginalMeasure.Occupied
