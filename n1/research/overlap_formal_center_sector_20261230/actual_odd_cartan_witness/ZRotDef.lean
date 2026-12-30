import LiftTest

/-! Fundamental diagonal rotations with half-angle argument. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

def zrotMat (s : ℝ) : Op F :=
  !![Complex.exp (-(s:ℂ)*Complex.I),0;0,Complex.exp ((s:ℂ)*Complex.I)]

theorem zrot_unitary (s : ℝ) : zrotMat s ∈ unitary (Op F) := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,zrotMat,F,Fin.sum_univ_succ,Matrix.star_apply,
      ← Complex.exp_conj,← Complex.exp_add]

theorem zrot_det (s : ℝ) : (zrotMat s).det = 1 := by
  simp [Matrix.det_fin_two,zrotMat,← Complex.exp_add]

def zrot (s : ℝ) : E := ⟨⟨zrotMat s,zrot_unitary s⟩,zrot_det s⟩

theorem zrot_fund (s : ℝ) :
    fund (zrot s) = !![Complex.exp (-(s:ℂ)*Complex.I),0;0,Complex.exp ((s:ℂ)*Complex.I)] := rfl

#print axioms zrot_unitary
#print axioms zrot_det
#print axioms zrot_fund
end Actual1655.EvenFlux
