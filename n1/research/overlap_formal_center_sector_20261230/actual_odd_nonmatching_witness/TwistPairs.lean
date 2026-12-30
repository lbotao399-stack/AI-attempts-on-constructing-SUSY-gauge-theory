import TwistWeyl

/-! Cancel the common magnetic phase and recover two commuting Weyl pairs. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem twist_comm (V D : Op I) (hv : V ∈ unitary (Op I))
    (h : Commute V D) : Commute (star V) D := by
  calc
    star V * D = star V * D * (V * star V) := by rw [hv.2,mul_one]
    _ = D * star V := by rw [← mul_assoc,mul_assoc (star V),← h.eq,← mul_assoc,hv.1,one_mul]

theorem twist_pairs (U V C T : Op I) (q : ℂ) (nq : q ≠ 0)
    (hv : V ∈ unitary (Op I))
    (uv : U * V = q • (V * U)) (uc : U * C = q • (C * U))
    (ct : C * T = q • (T * C)) (vc : Commute V C) (vt : Commute V T) :
    let S := star V * C
    S * T = q • (T * S) ∧ Commute U S ∧ Commute V S := by
  dsimp only
  have back : star V * U = q • (U * star V) := by
    calc
      _ = star V * (U * V) * star V := by
        rw [mul_assoc, mul_assoc, hv.2, mul_one]
      _ = _ := by rw [uv,mul_smul_comm,smul_mul_assoc,← mul_assoc,hv.1,one_mul]
  refine ⟨?_,?_,?_⟩
  · rw [mul_assoc,ct,mul_smul_comm,← mul_assoc,(twist_comm V T hv vt).eq,mul_assoc]
  · apply smul_right_injective (Op I) nq
    change q • (U * (star V * C)) = q • (star V * C * U)
    rw [← mul_assoc,← smul_mul_assoc,← back,mul_assoc,uc,mul_smul_comm,mul_assoc]
  · exact (show Commute V (star V) by rw [Commute,SemiconjBy,hv.2,hv.1]).mul_right vc

theorem twist_period (V C : Op I) (hv : V ∈ unitary (Op I)) (vc : Commute V C)
    (m : ℕ) (v : V ^ m = 1) (c : C ^ m = 1) : (star V * C) ^ m = 1 := by
  rw [(twist_comm V C hv vc).mul_pow,← star_pow,v,c,star_one,mul_one]

#print axioms twist_comm
#print axioms twist_pairs
#print axioms twist_period
end Actual1655.EvenFlux
