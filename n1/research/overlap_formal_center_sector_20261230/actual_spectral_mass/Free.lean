import Factor
import YM.CF.Lattice.Bare

/-! Recover a left inverse on the full free Majorana field from the
two inverse laws on the projected chiral map. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral

/-- For A the positive grading projector and P the Wilson-band projector,
ΓD = A + P − 1. Left multiplication by A and P gives AP and PA. -/
theorem full_left_inverse {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (W : WilsonFrame I) (h : Safe W.H) (J : Op I)
    (r : W.overlap * projector W.H * J = W.plus)
    (l : J * (W.overlap * projector W.H) = projector W.H) :
    (J * W.plus + star J * projector W.H - 1) * W.chir * W.overlap = 1 := by
  let A := W.plus
  let P := projector W.H
  have split : W.chir * W.overlap = A + P - 1 := by
    dsimp only [A,P]
    rw [WilsonFrame.overlap,Algebra.mul_smul_comm,mul_add,mul_one,
        ← mul_assoc W.chir W.chir,W.chirSq,one_mul,WilsonFrame.plus,projector]
    module
  have a : A * (W.chir * W.overlap) = A * P := by
    rw [split,mul_sub,mul_add,show A * A = A from W.plusSq,mul_one]
    abel
  have p : P * (W.chir * W.overlap) = P * A := by
    rw [split,mul_sub,mul_add,show P * P = P from h.projection.isIdempotentElem,mul_one]
    abel
  rw [W.overlap_action h] at l r
  have adj : star J * (P * A) = A := by
    have e := congrArg star r
    rw [star_mul,star_mul,h.projection.isSelfAdjoint.star_eq,W.plusStar.star_eq] at e
    exact e
  change (J * A + star J * P - 1) * W.chir * W.overlap = 1
  rw [mul_assoc,sub_mul,add_mul,one_mul,mul_assoc J,mul_assoc (star J),a,p,adj,
      show J * (A * P) = P from l,split]
  abel

theorem free_left_inverse (N : Side) :
    ∃ L : Op (Model N), L * (rotated axes (1 : Bkg N)).overlap = 1 := by
  let R := rotateMatter axes
  obtain ⟨J,r,l⟩ := periodic_K R N
  exact ⟨_, full_left_inverse (emptyFrame R N) (emptyBand R N) J r l⟩

theorem free_dim (N : Side) : kernelDim (1 : Bkg N) 0 = 0 := by
  obtain ⟨L,h⟩ := free_left_inverse N
  have ker : LinearMap.ker (Matrix.mulVecLin (rotated axes (1 : Bkg N)).overlap) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    rw [Matrix.mulVecLin_apply] at hv
    have he := congrArg (fun x => L *ᵥ x) hv
    rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec,Matrix.mulVec_zero] at he
    exact he
  rw [kernelDim,zero_smul,sub_zero,ker]
  simp

#print axioms full_left_inverse
#print axioms free_left_inverse
#print axioms free_dim
end Actual1655.Spectral
