import XuGap.PhysicalModes

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Even-dimensional null spaces for the real symplectic representation
-/

attribute [local instance] slot_nonzero
variable {n : ℕ}

theorem twice_J (M : Op n) :
    liftSpin spinJ * (liftSpin spinJ * M) = -M := by
  ext i j
  let J := slotSwap n
  rw [left_J,left_J,J.opposite,J.twice,← mul_assoc,mul_neg,J.square,neg_one_mul,
    Matrix.neg_apply]

theorem J_inverse {n : ℕ} : liftSpin (n := n) spinJ * (-liftSpin spinJ) = 1 := by
  have h := twice_J (1:Op n)
  rw [mul_one] at h
  rw [mul_neg,h,neg_neg]

theorem J_kernel (T : Op n) (v : Slot n → ℂ) :
    (-liftSpin spinJ * T) *ᵥ v = 0 ↔ T *ᵥ v = 0 := by
  constructor
  · intro h
    have t := congrArg (fun w => liftSpin (n := n) spinJ *ᵥ w) h
    simpa only [Matrix.mulVec_mulVec,← mul_assoc,J_inverse,one_mul,Matrix.mulVec_zero] using t
  · intro h
    rw [← Matrix.mulVec_mulVec,h,Matrix.mulVec_zero]

variable [NeZero n]

theorem even_symplectic_kernel (T : Op n) (ht : star T = T) (hf : (slotSwap n).fixed T) :
    Even (Module.finrank ℂ (LinearMap.ker T.mulVecLin)) := by
  let M : Op n := -liftSpin spinJ * T
  have s : Skew (orderedMatrix M) := fun _ _ => skew_form T ht hf _ _
  have hk (u : Slot n → ℂ) : orderRow u ᵥ* orderedMatrix M = 0 ↔ T *ᵥ u = 0 :=
    (transpose_kernel M s u).trans (J_kernel T u)
  let E : LinearMap.ker T.mulVecLin ≃ₗ[ℂ] radical (orderedMatrix M) := {
    toFun := fun u => ⟨orderRow u.val,(hk _).mpr u.property⟩
    invFun := fun z => ⟨unsort _ z.val,(hk _).mp
      (by rw [orderRow_unsort]; exact z.property)⟩
    left_inv := fun u => Subtype.ext (unsort_orderRow _)
    right_inv := fun z => Subtype.ext (orderRow_unsort _)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [E.finrank_eq]
  exact (leading_degree _ s (slot_even n)).2.2.1

#print axioms XuGap.OriginalMeasure.twice_J
#print axioms XuGap.OriginalMeasure.J_inverse
#print axioms XuGap.OriginalMeasure.J_kernel
#print axioms XuGap.OriginalMeasure.even_symplectic_kernel

end XuGap.OriginalMeasure
