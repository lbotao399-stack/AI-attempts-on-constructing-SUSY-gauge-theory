import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Original (11.3)-(11.4) exact determinant/constant-Haar factor
at a fixed roster. E=A C-I is the actual ratio residual.
Trace-log series convergence is separate; no arbitrary determinant
or alternative Gaussian normalization is introduced. -/
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
theorem actualOldNativeExpHalfLogSqRoot432(x:ℝ)(hx:0<x):
    Real.exp (Real.log x/2)=Real.sqrt x:=by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx]
  congr 1
  ring
theorem actualOldNativeGaussianDetFactor432(A C Aflat:Matrix G G ℝ)
    (hA:0<A.det)(hC:0<C.det)(hF:0<Aflat.det)
    (sg:ℝ)(hsg:0<sg)(nActive nFrozen nNonTree:ℕ)(hn:nNonTree=nActive+nFrozen):
    let E:=A*C-1
    sg^nActive*Real.sqrt C.det=
      (sg^nNonTree*(Real.sqrt Aflat.det)⁻¹)*(sg^nFrozen)⁻¹*
        Real.exp (-(Real.log A.det-Real.log Aflat.det)/2+Real.log (1+E).det/2):=by
  dsimp only
  have hEq:((1+(A*C-1)):Matrix G G ℝ)=A*C:=by abel
  rw [hEq]
  have hAC:0<(A*C).det:=by rw [Matrix.det_mul];positivity
  rw [show -(Real.log A.det-Real.log Aflat.det)/2+Real.log (A*C).det/2=
      Real.log Aflat.det/2+Real.log (A*C).det/2-Real.log A.det/2 by ring,
    Real.exp_sub,Real.exp_add,
    actualOldNativeExpHalfLogSqRoot432 _ hF,
    actualOldNativeExpHalfLogSqRoot432 _ hAC,
    actualOldNativeExpHalfLogSqRoot432 _ hA,Matrix.det_mul,Real.sqrt_mul hA.le,
    hn,pow_add]
  have hsA:Real.sqrt A.det≠0:=(Real.sqrt_pos.2 hA).ne'
  have hsF:Real.sqrt Aflat.det≠0:=(Real.sqrt_pos.2 hF).ne'
  have hsP:sg^nFrozen≠0:=pow_ne_zero _ hsg.ne'
  field_simp [hsA,hsF,hsP]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianDetFactor432
