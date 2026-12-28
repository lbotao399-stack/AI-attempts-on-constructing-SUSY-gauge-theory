import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace XuGap.ActualNativeAdjointEnergy
noncomputable section
open scoped BigOperators Matrix InnerProduct
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Raw finite Euclidean energy bound transfers with the same constant
to the actual conjugate transpose, not to an unrelated comparator. -/
theorem matrix_adjoint_energy (A:Matrix I I ℂ) (C:ℝ) (hC:0≤C)
    (h:∀ v:I→ℂ,∑ i,‖A.mulVec v i‖^2≤C^2*∑ i,‖v i‖^2) (v:I→ℂ):
    ∑ i,‖Aᴴ.mulVec v i‖^2≤C^2*∑ i,‖v i‖^2:=by
  let E:=EuclideanSpace ℂ I
  let T:E→L[ℂ] E:=LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  have hn (x:E):‖T x‖≤C*‖x‖:=by
    have hh:=h ((WithLp.equiv 2 (I→ℂ)) x)
    have hs:‖T x‖^2≤C^2*‖x‖^2:=by
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
      change ∑ i,‖(A.mulVec ((WithLp.equiv 2 (I→ℂ)) x)) i‖^2≤C^2*∑ i,‖((WithLp.equiv 2 (I→ℂ)) x) i‖^2
      exact hh
    have hcn:0≤C*‖x‖:=by positivity
    nlinarith [norm_nonneg (T x)]
  have hT:‖T‖≤C:=ContinuousLinearMap.opNorm_le_bound T hC hn
  have hT':‖ContinuousLinearMap.adjoint T‖≤C:=by
    rw [LinearIsometryEquiv.norm_map]
    exact hT
  let x:E:=(WithLp.equiv 2 (I→ℂ)).symm v
  have hh:‖ContinuousLinearMap.adjoint T x‖≤C*‖x‖:=
    (ContinuousLinearMap.adjoint T).le_of_opNorm_le hT' x
  have hmat:ContinuousLinearMap.adjoint T x=Matrix.toEuclideanLin Aᴴ x:=by
    unfold T
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_eq_toCLM_adjoint]
    rfl
  rw [hmat] at hh
  have hs:‖Matrix.toEuclideanLin Aᴴ x‖^2≤C^2*‖x‖^2:=by
    have he:=pow_le_pow_left₀ (norm_nonneg _) hh 2
    simpa only [mul_pow] using he
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at hs
  change ∑ i,‖Aᴴ.mulVec v i‖^2≤C^2*∑ i,‖v i‖^2 at hs
  exact hs

end
end XuGap.ActualNativeAdjointEnergy
#print axioms XuGap.ActualNativeAdjointEnergy.matrix_adjoint_energy
