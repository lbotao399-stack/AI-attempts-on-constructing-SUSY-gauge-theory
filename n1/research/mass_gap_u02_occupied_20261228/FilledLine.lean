import XuGap.WilsonSplit
import XuGap.ParticleAdjoint
import XuGap.CARBlocks

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Physical occupied subspaces and their exact annihilation rules

The transpose in the second equation is essential. A creation
column transforms by the conjugate change of basis.
-/

variable {n : ℕ}

structure Filled (P : Op n) (V : Ket (Slot n)) : Prop where
  empty : ∀ f, destroy n (f ᵥ* (1-P)) V = 0
  full : ∀ f, create n (f ᵥ* Pᵀ) V = 0

variable [NeZero n]

theorem reference_filled (e : Even n) : Filled (posChir n) (reference n) where
  empty f := by
    change destroy n (f ᵥ* negChir n) _ = _
    rw [destroy,backward_apply,Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,neg_quat.sq,
      neg_posJ,Matrix.vecMul_zero,map_zero,sub_zero,reference_annihilated e]
  full f := by
    rw [pos_transpose,create,backward_apply,Matrix.vecMul_vecMul,pos_neg,
      Matrix.vecMul_zero,map_zero,zero_sub,LinearMap.neg_apply,reference_annihilated e,neg_zero]

variable {β : ℝ} {U : Config n} (ha : gaugeDensity β U ≠ 0)
include ha

theorem original_destroy (f : Test (Slot n)) :
    destroy n f (original U) = originalColumn n (f ᵥ* wilsonSpace U) (original U) := by
  apply LinearMap.ext
  intro a
  rw [destroy,backward_apply,LinearMap.sub_apply,LinearMap.sub_apply,slotX_apply,slotY_apply,
    original_centered ha,original_remove ha,column_apply,
    Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,← destruction_matrix,
    Matrix.vecMul_add,map_add,LinearMap.add_apply,map_add,mul_add,neg_mul,neg_mul]
  abel

theorem original_create (f : Test (Slot n)) :
    create n f (original U) =
      -(originalColumn n (f ᵥ* (Jslot n * (1-wilsonSpace U))) (original U)) := by
  apply LinearMap.ext
  intro a
  rw [create,backward_apply,LinearMap.sub_apply,LinearMap.sub_apply,slotY_apply,slotX_apply,
    original_remove ha,original_centered ha,LinearMap.neg_apply,column_apply,
    Matrix.vecMul_vecMul,Matrix.vecMul_vecMul,← creation_matrix,
    Matrix.vecMul_add,map_add,LinearMap.add_apply,map_add,neg_mul,neg_mul,neg_neg,mul_add]
  abel

theorem original_filled : Filled (wilsonSpace U) (original U) where
  empty f := by
    rw [original_destroy ha,Matrix.vecMul_vecMul,sub_mul,one_mul,(wilson_quat ha).sq,
      sub_self,Matrix.vecMul_zero,map_zero,LinearMap.zero_apply]
  full f := by
    rw [original_create ha,Matrix.vecMul_vecMul,← mul_assoc,(wilson_quat ha).transposed,
      mul_assoc,mul_sub,mul_one,(wilson_quat ha).sq,sub_self,mul_zero,Matrix.vecMul_zero,
      map_zero,LinearMap.zero_apply,neg_zero]

#print axioms XuGap.OriginalMeasure.Occupied.reference_filled
#print axioms XuGap.OriginalMeasure.Occupied.original_destroy
#print axioms XuGap.OriginalMeasure.Occupied.original_create
#print axioms XuGap.OriginalMeasure.Occupied.original_filled

end XuGap.OriginalMeasure.Occupied
