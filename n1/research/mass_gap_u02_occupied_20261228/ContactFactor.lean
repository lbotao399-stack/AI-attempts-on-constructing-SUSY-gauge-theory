import XuGap.ExteriorContact

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Contact polynomials acting on the dual exterior algebra

For a pair of rows the action of ηᵤηᵥ on coefficients is the
composition of right contractions in the order BᵤBᵥ.
-/

open ExteriorAlgebra
variable {I : Type}

def factorPair (t : ℂ) (u v : Test I) : Bra I := 1 - t • (gen u * gen v)

theorem pair_sq (u v : Test I) : gen u * gen v * (gen u * gen v) = 0 := by
  have h : gen v * gen u = -(gen u * gen v) :=
    eq_neg_iff_add_eq_zero.mpr (ι_add_mul_swap _ _)
  have d : gen u * gen u = 0 := ι_sq_zero _
  rw [mul_assoc,← mul_assoc (gen v),h,neg_mul,mul_neg,← mul_assoc,
    ← mul_assoc,d,zero_mul,zero_mul,neg_zero]

theorem factorPair_inv (t : ℂ) (u v : Test I) :
    factorPair t u v * factorPair (-t) u v = 1 := by
  rw [factorPair,factorPair,neg_smul,sub_neg_eq_add,sub_mul,one_mul,mul_add,
    mul_one,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,pair_sq,smul_zero,smul_zero,
    add_zero,add_sub_cancel_right]

variable [Fintype I]

theorem remove_repeat (u : Test I) (a : Bra I) : remove u (remove u a) = 0 :=
  CliffordAlgebra.contractRight_contractRight (pairing u) a

def sourceAction : Bra I →ₐ[ℂ] Acting I :=
  ExteriorAlgebra.lift ℂ ⟨remove,fun u => LinearMap.ext (remove_repeat u)⟩

theorem action_gen (u : Test I) : sourceAction (gen u) = remove u := by
  rw [sourceAction,gen,lift_ι_apply]

theorem act_pair (t : ℂ) (u v : Test I) (a : Bra I) :
    sourceAction (factorPair t u v) a = a - t • remove u (remove v a) := by
  rw [factorPair,map_sub,map_one,map_smul,map_mul,action_gen,action_gen]
  rfl

#print axioms XuGap.OriginalMeasure.Occupied.pair_sq
#print axioms XuGap.OriginalMeasure.Occupied.factorPair_inv
#print axioms XuGap.OriginalMeasure.Occupied.remove_repeat
#print axioms XuGap.OriginalMeasure.Occupied.action_gen
#print axioms XuGap.OriginalMeasure.Occupied.act_pair

end XuGap.OriginalMeasure.Occupied
