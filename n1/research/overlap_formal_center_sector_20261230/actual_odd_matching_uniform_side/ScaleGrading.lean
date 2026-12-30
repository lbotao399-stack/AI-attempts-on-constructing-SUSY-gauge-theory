import ScaleSpin

/-! The same negative-grade line gives the negative eigenvalue of
each signed plane spin operator separately. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat Matrix
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

theorem matchingLow_pair {N : Side} (m : Matching) (u : Site N → ℂ)
    (i j : Axis) (pair : (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3)) :
    planeJ (oriented N m 0) i j *ᵥ twoGround u (matchingLow m) =
      -twoGround u (matchingLow m) := by
  let S := spin N (Fin 1)
  change (Complex.I • (S (gammaOp (matchingAxis m i)) * S (gammaOp (matchingAxis m j)))) *ᵥ _ = _
  unfold S
  rw [spin_mul,Matrix.smul_mulVec]
  funext ⟨x,k,a⟩
  have ea : a = 0 := Subsingleton.elim _ _
  subst a
  simp only [Pi.smul_apply,smul_eq_mul,spin,jump_replicate,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul]
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases m <;> fin_cases k <;>
    simp [matchingAxis,gammaOp,Matrix.mul_apply,matchingLow,twoGround,SpinIdx,
      Fin.sum_univ_succ,Matrix.cons_val_two,Matrix.cons_val_three,Complex.I_mul_I]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]

#print axioms matchingLow_pair
end Actual1655.EvenFlux
