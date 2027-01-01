import ActualOldNativeDetDerivativeIdentity432
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Exact finite Jacobi logarithmic derivative of the actual
linear path B+tE at every nonsingular point. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeDetDerivativeAffineLog432
    (B E:Matrix I I ℝ)(s:ℝ)(hs:((B+s•E).det:ℝ)≠0):
    HasDerivAt (fun t:ℝ=>Real.log ((B+t•E).det))
      (Matrix.trace ((B+s•E)⁻¹*E)) s:=by
  let A:Matrix I I ℝ:=B+s•E
  have hU:IsUnit A.det:=isUnit_iff_ne_zero.mpr hs
  have hfac (t:ℝ):(B+t•E)=A*(1+(t-s)•(A⁻¹*E)):=by
    rw [mul_add,mul_one,Matrix.mul_smul,Matrix.mul_nonsing_inv_cancel_left _ _ hU]
    dsimp [A]
    rw [add_assoc,←add_smul]
    congr 2
    ring
  have hdet:∀t:ℝ,(B+t•E).det=A.det*(1+(t-s)•(A⁻¹*E)).det:=by
    intro t;rw [hfac t,Matrix.det_mul]
  have hsub:HasDerivAt (fun t:ℝ=>t-s) 1 s:=(hasDerivAt_id s).sub_const s
  have hzero:s-s=0:=sub_self s
  have hbase:=actualOldNativeDetDerivativeIdentity432 (A⁻¹*E)
  have hc:HasDerivAt (fun t:ℝ=>((1+(t-s)•(A⁻¹*E)).det))
      (Matrix.trace (A⁻¹*E)) s:=by
    simpa [Function.comp_def] using hbase.comp_of_eq s hsub hzero.symm
  have hD:HasDerivAt (fun t:ℝ=> (B+t•E).det) (A.det*Matrix.trace (A⁻¹*E)) s:=by
    simp_rw [hdet]
    exact hc.const_mul A.det
  have hlog:= (Real.hasDerivAt_log hs).comp s hD
  change HasDerivAt (fun t:ℝ=>Real.log ((B+t•E).det))
    (A.det⁻¹*(A.det*Matrix.trace (A⁻¹*E))) s at hlog
  rw [←mul_assoc,inv_mul_cancel₀ (show A.det≠0 from hs),one_mul] at hlog
  exact hlog
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetDerivativeAffineLog432
