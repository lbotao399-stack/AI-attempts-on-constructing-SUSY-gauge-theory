import TargetMagneticSupport.Kernel
import TargetMagneticSupport.Symmetric

/-! Two times the Hermitian part after testing with the Wilson kernel dominates the covariant differences. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open YM.CF
open scoped MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

variable (W : WilsonFrame n)

omit [Nonempty n] in
theorem tested :
    star (W.chir + cfc Real.sign W.H) * W.H +
    star W.H * (W.chir + cfc Real.sign W.H) =
    W.H0 + star W.H0 + (cfc Real.sign W.H * W.H + star (cfc Real.sign W.H * W.H)) := by
  rw [star_add,add_mul,mul_add,star_mul,W.chirSA.star_eq,
    (show IsSelfAdjoint (cfc Real.sign W.H) from IsSelfAdjoint.cfc).star_eq,
    left W,right W]
  abel

theorem energy (h : ∀ i j, Commute (W.T i) (W.T j)) :
    (∑ i, bond W i) ≤ star (W.chir + cfc Real.sign W.H) * W.H +
      star W.H * (W.chir + cfc Real.sign W.H) := by
  have b := frame_lower W h
  have c : 1 ≤ star (cfc Real.sign W.H * W.H) := by
    have s := IsSelfAdjoint.of_nonneg (zero_le_one.trans b)
    rw [s.star_eq]
    exact b
  rw [tested,part]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add b c))
  exact le_of_eq (by abel)

theorem fixed (h : ∀ i j, Commute (W.T i) (W.T j)) (u : n → ℂ)
    (a : (W.chir + cfc Real.sign W.H) *ᵥ u = 0) (i : Fin 4) : W.T i *ᵥ u = u := by
  have e : bond W i ≤ ∑ j, bond W j := Finset.single_le_sum
    (f := bond W) (fun _ _ => star_mul_self_nonneg _) (Finset.mem_univ i)
  have q := null _ _ (1-W.T i) (e.trans (energy W h)) u a
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at q
  exact (sub_eq_zero.mp q).symm

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.tested
#print axioms TargetMagneticSupport.energy
#print axioms TargetMagneticSupport.fixed
