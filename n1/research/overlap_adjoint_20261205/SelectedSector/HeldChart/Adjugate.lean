import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! In two dimensions adjugation is linear. Its action on powers gives exactly the determinant-one constraint on a traceless exponential. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

def adj : Mat2 →L[ℂ] Mat2 :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.adjugate
    map_add' A B := by
      simp only [Matrix.adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [add_comm]
    map_smul' c A := by
      simp only [Matrix.adjugate_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp }

theorem adj_exp (A : Mat2) : (exp A).adjugate = exp A.adjugate := by
  change adj (exp A) = exp A.adjugate
  rw [exp_eq_tsum ℂ, adj.map_tsum (expSeries_summable' A)]
  apply tsum_congr
  intro i
  rw [map_smul]
  exact congrArg _ (Matrix.adjugate_pow A i)

theorem det_exp (A : Mat2) (h : A.adjugate = -A) : (exp A).det = 1 := by
  have e := Matrix.adjugate_mul (exp A)
  have m : exp (-A) * exp A = 1 := (exp_add_of_commute (Commute.refl A).neg_left).symm.trans (by rw [neg_add_cancel,exp_zero])
  rw [adj_exp,h,m] at e
  have z := congrArg (fun B : Mat2 => B 0 0) e.symm
  simpa using z

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.adj
#print axioms XuGap.HeldChart.adj_exp
#print axioms XuGap.HeldChart.det_exp
