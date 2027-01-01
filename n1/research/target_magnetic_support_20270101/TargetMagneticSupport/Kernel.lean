import TargetMagneticSupport.Sign

/-! The domination of one Gram form forces the associated vector to vanish on the kernel. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open YM.CF
open scoped MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n]
theorem gram (X Y : Op n) (u v : n → ℂ) :
    star u ⬝ᵥ (star X * Y) *ᵥ v = star (X *ᵥ u) ⬝ᵥ Y *ᵥ v := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  rfl

theorem null (X Y T : Op n) (b : star T * T ≤ star X * Y + star Y * X)
    (v : n → ℂ) (h : X *ᵥ v = 0) : T *ᵥ v = 0 := by
  have p : (star X * Y + star Y * X - star T * T).PosSemidef := b
  have q := p.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    gram,gram,gram,h,star_zero,zero_dotProduct,dotProduct_zero,add_zero,zero_sub,
    neg_nonneg] at q
  exact dotProduct_star_self_eq_zero.mp (le_antisymm q (dotProduct_star_self_nonneg _))

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.gram
#print axioms TargetMagneticSupport.null
