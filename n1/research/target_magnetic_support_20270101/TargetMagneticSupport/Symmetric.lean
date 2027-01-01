import TargetMagneticSupport.Sign

/-! Cancellation of the four skew terms in the Hermitian part of the Wilson operator. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open YM.CF
open scoped MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n]

variable (W : WilsonFrame n)

def bond (i : Fin 4) := star (1-W.T i) * (1-W.T i)

theorem both (i : Fin 4) : W.inc i + star (W.inc i) = bond W i := by
  rw [W.star_inc,WilsonFrame.inc,W.lap_factor,bond]
  module

theorem part :
    W.H0 + star W.H0 = -1 + -1 + ∑ i, bond W i := by
  rw [WilsonFrame.H0,star_add, star_sum, star_neg, star_one]
  simp_rw [← both W]
  rw [Finset.sum_add_distrib]
  abel

theorem left : W.chir * W.H = W.H0 := by
  rw [WilsonFrame.H,← mul_assoc,W.chirSq,one_mul]

theorem right : star W.H * W.chir = star W.H0 := by
  rw [← left W,star_mul,W.chirSA.star_eq]

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.bond
#print axioms TargetMagneticSupport.both
#print axioms TargetMagneticSupport.part
#print axioms TargetMagneticSupport.left
#print axioms TargetMagneticSupport.right
