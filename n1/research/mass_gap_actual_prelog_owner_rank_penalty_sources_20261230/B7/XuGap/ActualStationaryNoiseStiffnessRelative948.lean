import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Literal November (8.36) at two current noise stiffnesses, same
incoming fine precision and actual rooted predictor. Matrices are in
finite physical counting coordinates, not unnormalized alias amplitudes.
No inverse of the coarse precision on its gradient/harmonic kernel. -/
noncomputable section
namespace XuGap.ActualStationaryNoiseStiffnessRelative948
open Matrix
open scoped Matrix
variable {F C:Type*}[Fintype F][Fintype C][DecidableEq C]

theorem actual_noise_stationary_relative
    (Kf:Matrix F F ℝ)(Q:Matrix C F ℝ)(A A':Matrix F C ℝ)
    (K K':Matrix C C ℝ)(κ κ':ℝ)
    (hS:Kfᵀ=Kf)(hS':K'ᵀ=K')
    (hA:Kf*A=Qᵀ*K)(hA':Kf*A'=Qᵀ*K')
    (hQ:Q*A=1-κ⁻¹ • K)(hQ':Q*A'=1-κ'⁻¹ • K'):
    K'=K+(κ⁻¹-κ'⁻¹) • (K'*K):=by
  have hcross:(Q*A')ᵀ*K=K'ᵀ*(Q*A):=by
    calc
      _=A'ᵀ*(Qᵀ*K):=by rw [Matrix.transpose_mul,Matrix.mul_assoc]
      _=A'ᵀ*(Kf*A):=by rw [hA]
      _=(Kf*A')ᵀ*A:=by rw [Matrix.transpose_mul,hS,Matrix.mul_assoc]
      _=K'ᵀ*(Q*A):=by rw [hA',Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  rw [hQ',Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,hS',hQ,
    Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul] at hcross
  calc
    K'=(K'-κ⁻¹ • (K'*K))+κ⁻¹ • (K'*K):=by abel
    _=(K-κ'⁻¹ • (K'*K))+κ⁻¹ • (K'*K):=by rw [←hcross]
    _=K+(κ⁻¹-κ'⁻¹) • (K'*K):=by rw [sub_smul]; abel

omit [Fintype F] in
theorem actual_noise_relative_resolve (K K' R:Matrix C C ℝ)(τ:ℝ)
    (h:K'=K+τ • (K'*K)) (hR:(1-τ • K)*R=1):
    K'=K*R:=by
  have hm:K'*(1-τ • K)=K:=by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul]
    nth_rw 1 [h]
    abel
  calc
    K'=K'*(1:Matrix C C ℝ):=by rw [Matrix.mul_one]
    _=K'*((1-τ • K)*R):=by rw [hR]
    _=K*R:=by rw [←Matrix.mul_assoc,hm]

end XuGap.ActualStationaryNoiseStiffnessRelative948
end
#print axioms XuGap.ActualStationaryNoiseStiffnessRelative948.actual_noise_stationary_relative
#print axioms XuGap.ActualStationaryNoiseStiffnessRelative948.actual_noise_relative_resolve
