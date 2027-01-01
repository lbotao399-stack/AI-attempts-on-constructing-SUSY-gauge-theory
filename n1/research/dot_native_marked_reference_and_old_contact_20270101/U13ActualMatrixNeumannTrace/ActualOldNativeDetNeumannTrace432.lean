import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Module
/-! True finite matrix Neumann series along the log-determinant
path, using infinity row norm, not a different covariance inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix Matrix.Norms.Operator BigOperators
variable {I:Type}[Fintype I][DecidableEq I][Nonempty I]
theorem actualOldNativeDetNeumannTrace432
    (E:Matrix I I ℝ)(s:ℝ)(h:‖s•E‖<1):
    ((1+s•E).det:ℝ)≠0 ∧
      HasSum (fun k:ℕ=>(-s)^k*Matrix.trace (E^(k+1)))
        (Matrix.trace ((1+s•E)⁻¹*E)):=by
  let T:Matrix I I ℝ:=(-s)•E
  have he:T= -(s•E):=by simp [T,neg_smul]
  have hT:‖T‖<1:=by rw [he,norm_neg];exact h
  have h1:1-T=1+s•E:=by rw [he,sub_neg_eq_add]
  have hu:IsUnit (1-T):=isUnit_one_sub_of_norm_lt_one hT
  refine ⟨isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (h1 ▸ hu)),?_⟩
  have hg:=hasSum_geom_series_inverse T hT
  rw [h1,←Matrix.nonsing_inv_eq_ringInverse] at hg
  have hs:=hg.mul_right E
  let tr:Matrix I I ℝ→L[ℝ]ℝ:=(Matrix.traceLinearMap I ℝ ℝ).toContinuousLinearMap
  have htr:=hs.mapL tr
  change HasSum (fun k:ℕ=>Matrix.trace (T^k*E)) (Matrix.trace ((1+s•E)⁻¹*E)) at htr
  convert htr using 1
  ext k
  change (-s)^k*Matrix.trace (E^(k+1))=Matrix.trace (((-s)•E)^k*E)
  rw [smul_pow,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,pow_succ]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetNeumannTrace432
