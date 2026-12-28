import XuGap.FilledLine

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Individual particle moves in the physical exterior representation
-/

variable {n : ℕ} (f g : Test (Slot n)) (V : Ket (Slot n))

theorem take_swap :
    destroy n f (destroy n g V) = -destroy n g (destroy n f V) := by
  rw [eq_neg_iff_add_eq_zero]
  exact DFunLike.congr_fun (particle_car.first f g) V

theorem give_swap :
    create n f (create n g V) = -create n g (create n f V) := by
  rw [eq_neg_iff_add_eq_zero]
  exact DFunLike.congr_fun (particle_car.second f g) V

theorem take_twice : destroy n f (destroy n f V) = 0 := by
  have h := take_swap f f V
  apply LinearMap.ext
  intro a
  have t := DFunLike.congr_fun h a
  rw [LinearMap.neg_apply] at t
  rw [LinearMap.zero_apply]
  linear_combination t / 2

theorem give_twice : create n f (create n f V) = 0 := by
  have h := give_swap f f V
  apply LinearMap.ext
  intro a
  have t := DFunLike.congr_fun h a
  rw [LinearMap.neg_apply] at t
  rw [LinearMap.zero_apply]
  linear_combination t / 2

theorem give_take :
    create n g (destroy n f V) = (g ⬝ᵥ f) • V - destroy n f (create n g V) := by
  rw [eq_sub_iff_add_eq,add_comm]
  exact DFunLike.congr_fun (particle_car.mixed f g) V

theorem take_give :
    destroy n f (create n g V) = (g ⬝ᵥ f) • V - create n g (destroy n f V) := by
  rw [eq_sub_iff_add_eq]
  exact DFunLike.congr_fun (particle_car.mixed f g) V

theorem stay_empty (h : destroy n f V = 0) : destroy n f (destroy n g V) = 0 := by
  rw [take_swap,h,map_zero,neg_zero]

theorem stay_full (h : create n f V = 0) : create n f (create n g V) = 0 := by
  rw [give_swap,h,map_zero,neg_zero]

variable [NeZero n]

theorem take_isometry (h : f ⬝ᵥ conjugated f = 1) (d : create n (conjugated f) V = 0) :
    fockForm (destroy n f V) (destroy n f V) = fockForm V V := by
  rw [particle_adjoint,give_take,d,map_zero,dotProduct_comm,h,one_smul,sub_zero]

theorem give_isometry (h : f ⬝ᵥ conjugated f = 1) (d : destroy n (conjugated f) V = 0) :
    fockForm (create n f V) (create n f V) = fockForm V V := by
  rw [creation_adjoint,take_give,d,map_zero,h,one_smul,sub_zero]

#print axioms XuGap.OriginalMeasure.Occupied.take_swap
#print axioms XuGap.OriginalMeasure.Occupied.give_swap
#print axioms XuGap.OriginalMeasure.Occupied.take_twice
#print axioms XuGap.OriginalMeasure.Occupied.give_twice
#print axioms XuGap.OriginalMeasure.Occupied.give_take
#print axioms XuGap.OriginalMeasure.Occupied.take_give
#print axioms XuGap.OriginalMeasure.Occupied.stay_empty
#print axioms XuGap.OriginalMeasure.Occupied.stay_full
#print axioms XuGap.OriginalMeasure.Occupied.take_isometry
#print axioms XuGap.OriginalMeasure.Occupied.give_isometry

end XuGap.OriginalMeasure.Occupied
