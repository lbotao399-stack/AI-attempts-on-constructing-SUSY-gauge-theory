import PencilFrame

/-! Transport the strengthened gap and half-overlap trace under a unitary
intertwiner of the Wilson kernels and chirality matrices. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

theorem pencil_unitary_lower (W V : WilsonFrame I) (X : Op I) (unit : X ∈ unitary (Op I))
    (hop : W.H*X = X*V.H) (b : (4/5:ℝ) • (1:Op I) ≤ V.H*V.H) :
    (4/5:ℝ) • (1:Op I) ≤ W.H*W.H := by
  have e := star_right_conjugate_le_conjugate b X
  rw [Matrix.mul_smul,mul_one,Matrix.smul_mul,unit.2,← mul_assoc X V.H,← hop,
    mul_assoc W.H X,← hop,← mul_assoc W.H W.H,mul_assoc,unit.2,mul_one] at e
  exact e

theorem pencil_unitary [Nonempty I] (W V : WilsonFrame I) (X : Op I)
    (unit : X ∈ unitary (Op I)) (hop : W.H*X = X*V.H) (chir : W.chir*X = X*V.chir)
    (b : (4/5:ℝ) • (1:Op I) ≤ V.H*V.H) :
    (4/5:ℝ) • (1:Op I) ≤ W.H*W.H ∧
    (W.chir * (1-W.overlap)).trace = (V.chir * (1-V.overlap)).trace := by
  have lo := pencil_unitary_lower W V X unit hop b
  have d := across_overlap W V X (pencil_safe W lo) (pencil_safe V b) hop chir
  have eq : (1-W.overlap) * X = X * (1-V.overlap) := by
    rw [sub_mul,one_mul,d,mul_sub,mul_one]
  have tr : W.chir * (1-W.overlap) * X = X * (V.chir*(1-V.overlap)) := by
    rw [mul_assoc,eq,← mul_assoc,chir,mul_assoc]
  refine ⟨lo,?_⟩
  calc
    _ = (W.chir * (1-W.overlap) * X * star X).trace := by rw [mul_assoc _ X,unit.2,mul_one]
    _ = _ := by rw [tr,Matrix.trace_mul_cycle,unit.1,one_mul]

#print axioms pencil_unitary_lower
#print axioms pencil_unitary
end Actual1655.EvenFlux
