import ShiftGap

/-! The scalar test follows a unitary change of the signed Wilson shifts.
Both the omitted direction and the spin penalty move with the basis. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

theorem move_laplacian (W W' : WilsonFrame I) (C : Op I) (hc : C ∈ unitary (Op I))
    (hop : ∀ i, C * W.T i = W'.T i * C) :
    C * scalarLap W = scalarLap W' * C := by
  have back (i : Axis) : C * star (W.T i) = star (W'.T i) * C := by
    have e := congrArg star (hop i)
    rw [star_mul,star_mul] at e
    calc
      _ = C * (star (W.T i) * star C) * C := by
        rw [mul_assoc, mul_assoc, hc.1,mul_one]
      _ = _ := by rw [e,← mul_assoc,hc.2,one_mul]
  rw [scalarLap,scalarLap,← scalarLap_formula,← scalarLap_formula,
    Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [WilsonFrame.lap,WilsonFrame.lap,mul_sub,sub_mul,mul_one,one_mul,
    Algebra.mul_smul_comm,Algebra.smul_mul_assoc,mul_add,add_mul,hop,back]

theorem move_tested (C : Op I) (hc : C ∈ unitary (Op I)) (A A' : Op I)
    (h : C * A = A' * C) (w : I → ℂ) :
    tested A (star C *ᵥ w) = tested A' w := by
  rw [tested,tested,Matrix.star_mulVec,show (star C)ᴴ = C from star_star C,
    ← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,h,
    Matrix.mulVec_mulVec,mul_assoc,hc.2,mul_one]

theorem move_scalar_test (W W' : WilsonFrame I) (u : I → ℂ)
    (s : ScalarTest W u) (C : Op I) (hc : C ∈ unitary (Op I))
    (hop : ∀ i, C * W.T i = W'.T i * C)
    (spin : spinSelector W' * C = C * spinSelector W) :
    ScalarTest W' (C *ᵥ u) := by
  intro w orth
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec] at orth
  have b := s (star C *ᵥ w) orth
  rw [← tested_one,move_tested C hc 1 1 (by rw [mul_one,one_mul]),tested_one,
    move_tested C hc _ _ (move_laplacian W W' C hc hop),
    move_tested C hc _ _ spin.symm] at b
  exact b

#print axioms move_laplacian
#print axioms move_tested
#print axioms move_scalar_test
end Actual1655.EvenFlux
