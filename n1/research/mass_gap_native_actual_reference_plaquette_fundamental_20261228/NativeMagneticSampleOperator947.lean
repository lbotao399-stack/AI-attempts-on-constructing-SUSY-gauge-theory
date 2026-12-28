import XuGap.NativePSU2947
namespace XuGap.NativeMagneticSampleOperator947
noncomputable section
open scoped Matrix.L2OpNorm Matrix BigOperators
open XuGap.NativePTransitions947 XuGap.NativePSU2947

/-- The actual matrix L² operator norm, not a coordinate maximum norm,
is bounded by four times the maximal entry for the fundamental SU2
matrix. -/
theorem entry_opNorm (A:Mat) (C:ℝ) (hC:0≤C) (h:∀ i j,‖A i j‖≤C):
    ‖A‖≤4*C:=by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y:=Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℂ) A x
  have hy (i:Fin 2): y i=∑ j:Fin 2,A i j*x j:=by
    exact congrArg (fun a:Fin 2→ℂ=>a i) (Matrix.piLp_equiv_toEuclideanCLM A x)
  have hrow (i:Fin 2):‖y i‖≤2*C*‖x‖:=by
    rw [hy]
    calc
      _≤∑ j:Fin 2,‖A i j*x j‖:=norm_sum_le _ _
      _≤∑ _j:Fin 2,C*‖x‖:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul]
        exact mul_le_mul (h i j) (PiLp.norm_apply_le x j) (norm_nonneg _) hC
      _=_:=by norm_num; ring
  have hsq:‖y‖^2≤(4*C*‖x‖)^2:=by
    rw [PiLp.norm_sq_eq_of_L2]
    have hh:∑ i:Fin 2,‖y i‖^2≤∑ _i:Fin 2,(2*C*‖x‖)^2:=
      Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    nlinarith [sq_nonneg (C*‖x‖)]
  change ‖y‖≤_
  nlinarith [norm_nonneg y,mul_nonneg hC (norm_nonneg x)]

/-- Every actual sampled SU2 matrix has exactly unit operator norm
together with its exact conjugate transpose inverse. -/
theorem unitary_opNorm (A:Mat) (h:Aᴴ*A=1):‖A‖=1:=by
  have hh:=Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [h,norm_one] at hh
  nlinarith [norm_nonneg A]

end
end XuGap.NativeMagneticSampleOperator947
#print axioms XuGap.NativeMagneticSampleOperator947.entry_opNorm
#print axioms XuGap.NativeMagneticSampleOperator947.unitary_opNorm
