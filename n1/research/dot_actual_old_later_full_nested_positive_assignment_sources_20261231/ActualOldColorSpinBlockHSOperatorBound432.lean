import ActualOldE1E2GroupedBarePathRoster
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Explicit physical 12-dimensional complex block norm
inequality, with actual native Euclidean operator norm and
literal full spin/color HS squared. No component clipping
or entrywise operator-norm substitution. Source only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section

theorem actualOldColorSpinBlock_opNorm_le_HS432 (B:OldColorSpinBlock):
    ‖B‖≤Real.sqrt (actualOldBlockHSsq B):=by
  classical
  have hHS:0≤actualOldBlockHSsq B:=by
    unfold actualOldBlockHSsq
    exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>sq_nonneg _
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  have hRow:∀i:OldFermionFiber,
      ‖(B.toEuclideanCLM v) i‖^2≤
        (∑j:OldFermionFiber,‖B i j‖^2)*(∑j:OldFermionFiber,‖v j‖^2):=by
    intro i
    have h0:‖(B.toEuclideanCLM v) i‖≤∑j:OldFermionFiber,‖B i j‖*‖v j‖:=by
      rw [show (B.toEuclideanCLM v) i=∑j:OldFermionFiber,B i j*v j by
        change (WithLp.ofLp (B.toEuclideanCLM v)) i=_
        rw [Matrix.ofLp_toEuclideanCLM]
        rfl]
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun j=>B i j*v j)
    have h1:(∑j:OldFermionFiber,‖B i j‖*‖v j‖)^2≤
        (∑j:OldFermionFiber,‖B i j‖^2)*(∑j:OldFermionFiber,‖v j‖^2):=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j=>‖B i j‖) (fun j=>‖v j‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans h1
  have hSq:‖B.toEuclideanCLM v‖^2≤actualOldBlockHSsq B*‖v‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    unfold actualOldBlockHSsq
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _=>hRow i
  have hT:0≤Real.sqrt (actualOldBlockHSsq B)*‖v‖:=by positivity
  have he:(Real.sqrt (actualOldBlockHSsq B)*‖v‖)^2=actualOldBlockHSsq B*‖v‖^2:=by
    rw [mul_pow,Real.sq_sqrt hHS]
  rw [←he] at hSq
  nlinarith [norm_nonneg (B.toEuclideanCLM v)]

end
end XuGap.ActualMicroscopicRowsU01
