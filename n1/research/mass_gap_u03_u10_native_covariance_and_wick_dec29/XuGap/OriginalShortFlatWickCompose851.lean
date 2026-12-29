import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
namespace XuGap.NativeSchwartz
open scoped BigOperators
variable {edge:Type*}[DecidableEq edge]
/-- Color the edges of one fixed original ordered matching by the
transfer step or the remaining coarse covariance. This is the exact
finite expansion using actual same-law covariance composition. -/
theorem originalShortComposeMatching851 (Cin Cstep Ccoarse:edge→ℂ)
    (M:Finset edge)(h:∀ e∈M,Cin e=Cstep e+Ccoarse e):
    (∑ A∈M.powerset,(∏ e∈A,Cstep e)*(∏ e∈M\A,Ccoarse e))=
      ∏ e∈M,Cin e:=by
  rw [←Finset.prod_add]
  exact Finset.prod_congr rfl (fun e he=>(h e he).symm)
/-- Literal Wick ordering subtraction before the transfer cancels its
own step covariance. All pairs of one fixed matching have the same
inherited global ordering sign (proved by even pair removal in the
source); the coefficient remaining is Wick ordering at the coarse
covariance pulled back by the actual open maps. -/
theorem originalShortWickTransferMatching851 (Cin Cstep Ccoarse:edge→ℂ)
    (M:Finset edge)(h:∀ e∈M,Cin e=Cstep e+Ccoarse e):
    (∑ A∈M.powerset,(∏ e∈A,-Cin e)*(∏ e∈M\A,Cstep e))=
      ∏ e∈M,-Ccoarse e:=by
  rw [←Finset.prod_add]
  apply Finset.prod_congr rfl
  intro e he
  rw [h e he]
  ring
#print axioms originalShortComposeMatching851
#print axioms originalShortWickTransferMatching851
end XuGap.NativeSchwartz
