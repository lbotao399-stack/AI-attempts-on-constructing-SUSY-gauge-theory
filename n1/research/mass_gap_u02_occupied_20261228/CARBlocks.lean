import XuGap.ParticleColumns

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Transport of the mixed slot metric under the chiral change of columns
-/

variable {n : ℕ}

theorem through_dot (M N : Op n) (f g : Test (Slot n)) :
    (f ᵥ* M) ⬝ᵥ (g ᵥ* N) = (f ᵥ* (M * Nᵀ)) ⬝ᵥ g := by
  rw [← Matrix.mulVec_transpose N g,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

theorem cross_zero (f g : Test (Slot n)) :
    (f ᵥ* posJ n) ⬝ᵥ (g ᵥ* negChir n) = 0 := by
  rw [through_dot,neg_transpose,posJ_neg,Matrix.vecMul_zero,zero_dotProduct]

theorem block_sum (f g : Test (Slot n)) :
    (g ᵥ* negChir n) ⬝ᵥ (f ᵥ* negChir n) +
    (f ᵥ* posJ n) ⬝ᵥ (g ᵥ* posJ n) = g ⬝ᵥ f := by
  rw [dotProduct_comm (f ᵥ* posJ n),through_dot,through_dot (posJ n),neg_transpose,
    posJ_transpose,mul_neg,posJ_sq,neg_neg,neg_quat.sq,← add_dotProduct,
    ← Matrix.vecMul_add,negChir,sub_add_cancel,Matrix.vecMul_one]

theorem four_terms {R : Type} [Ring R] (A B C D : R) :
    (A-B)*(C-D) + (C-D)*(A-B) =
    (A*C+C*A) + (B*D+D*B) - (A*D+D*A) - (C*B+B*C) := by
  simp only [sub_mul,mul_sub]
  abel

structure CAR (A B : Column (Slot n)) : Prop where
  first : ∀ f g, A f * A g + A g * A f = 0
  second : ∀ f g, B f * B g + B g * B f = 0
  mixed : ∀ f g, A f * B g + B g * A f = (g ⬝ᵥ f) • (1 : Mode (Slot n))

theorem CAR.swap {A B : Column (Slot n)} (h : CAR A B) : CAR B A where
  first := h.second
  second := h.first
  mixed f g := by rw [add_comm,h.mixed,dotProduct_comm]

theorem CAR.backward_self {A B : Column (Slot n)} (h : CAR A B) (f g : Test (Slot n)) :
    backward A B f * backward A B g + backward A B g * backward A B f = 0 := by
  rw [backward_apply,backward_apply,four_terms,h.first,h.second,h.mixed,h.mixed,
    cross_zero,cross_zero,zero_smul,add_zero,sub_zero,sub_zero]

theorem CAR.backward_pair {A B : Column (Slot n)} (h : CAR A B) :
    CAR (backward A B) (backward B A) where
  first := h.backward_self
  second := h.swap.backward_self
  mixed f g := by
    rw [backward_apply,backward_apply,four_terms,h.mixed,
      add_comm (B _ * A _),h.mixed,h.first,h.second,sub_zero,sub_zero,← add_smul,block_sum]

theorem particle_car : CAR (destroy n) (create n) :=
  CAR.backward_pair (show CAR (slotX n) (slotY n) from ⟨slotXX,slotYY,slotXY⟩)

#print axioms XuGap.OriginalMeasure.Occupied.through_dot
#print axioms XuGap.OriginalMeasure.Occupied.cross_zero
#print axioms XuGap.OriginalMeasure.Occupied.block_sum
#print axioms XuGap.OriginalMeasure.Occupied.four_terms
#print axioms XuGap.OriginalMeasure.Occupied.CAR.swap
#print axioms XuGap.OriginalMeasure.Occupied.CAR.backward_self
#print axioms XuGap.OriginalMeasure.Occupied.CAR.backward_pair
#print axioms XuGap.OriginalMeasure.Occupied.particle_car

end XuGap.OriginalMeasure.Occupied
