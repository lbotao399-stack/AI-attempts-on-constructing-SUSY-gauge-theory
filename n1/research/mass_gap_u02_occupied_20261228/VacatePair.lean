import XuGap.SpinPairs
import XuGap.DonorMove

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Emptying a full physical plus pair

The pair is emptied in the adjoint order. All independent occupied
or vacant conditions are preserved, as is the donor phase.
-/

variable {n : ℕ} (x y : PairSlot n) (V : Ket (Slot n))

def vacate (x : PairSlot n) : Mode (Slot n) :=
  destroy n (atSpin x 1) * destroy n (atSpin x 0)

theorem vacate_keep (s : Fin 4) (hv : destroy n (atSpin y s) V = 0) :
    destroy n (atSpin y s) (vacate x V) = 0 := by
  rw [vacate,Module.End.mul_apply]
  exact stay_empty (atSpin y s) (atSpin x 1) (destroy n (atSpin x 0) V)
    (stay_empty (atSpin y s) (atSpin x 0) V hv)

theorem vacate_zero : destroy n (atSpin x 0) (vacate x V) = 0 := by
  rw [vacate,Module.End.mul_apply]
  exact stay_empty (atSpin x 0) (atSpin x 1) (destroy n (atSpin x 0) V) (take_twice (atSpin x 0) V)

theorem vacate_one : destroy n (atSpin x 1) (vacate x V) = 0 := by
  rw [vacate,Module.End.mul_apply]
  exact take_twice (atSpin x 1) (destroy n (atSpin x 0) V)

theorem vacate_away (s : Fin 4) (h : y ≠ x) (hv : create n (atSpin y s) V = 0) :
    create n (atSpin y s) (vacate x V) = 0 := by
  rw [vacate,Module.End.mul_apply,give_take,give_take]
  simp only [spin_dot,h,false_and,if_false,hv,zero_smul,map_zero,sub_zero]

theorem vacate_full (h : create n (atSpin x 1) V = 0) :
    create n (atSpin x 1) (destroy n (atSpin x 0) V) = 0 := by
  rw [give_take,spin_dot,if_neg (fun t => (by decide : (1:Fin 4) ≠ 0) t.2),zero_smul,h,map_zero,sub_zero]

variable [NeZero n]

theorem vacate_donor (h : create n (atSpin x 0) V = 0) : donor n (vacate x V) = donor n V := by
  have t := spin_unit x 0
  rw [spin_real] at t
  rw [vacate,Module.End.mul_apply,← spin0_J,pair_remove_donor _ _ t h]

theorem vacate_norm (h : create n (atSpin x 0) V = 0) (g : create n (atSpin x 1) V = 0) :
    fockForm (vacate x V) (vacate x V) = fockForm V V := by
  have z := vacate_full x V g
  rw [vacate,Module.End.mul_apply,take_isometry _ _ (spin_unit x 1),
    take_isometry _ _ (spin_unit x 0)]
  · rw [spin_real]; assumption
  · rw [spin_real]; assumption

#print axioms XuGap.OriginalMeasure.Occupied.vacate_keep
#print axioms XuGap.OriginalMeasure.Occupied.vacate_zero
#print axioms XuGap.OriginalMeasure.Occupied.vacate_one
#print axioms XuGap.OriginalMeasure.Occupied.vacate_away
#print axioms XuGap.OriginalMeasure.Occupied.vacate_full
#print axioms XuGap.OriginalMeasure.Occupied.vacate_donor
#print axioms XuGap.OriginalMeasure.Occupied.vacate_norm

end XuGap.OriginalMeasure.Occupied
