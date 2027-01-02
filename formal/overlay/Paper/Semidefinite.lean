import Paper.Majorana

/-! # Sign at a possibly singular endpoint

Add a real positive multiple of the identity before taking the limit.
The covariance need never be inverted. -/

namespace Paper.Majorana
open Matrix Complex Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

theorem nonnegative (e : ι × Bool ≃ n) (C G K : Matrix n n ℂ)
    (c : pfaffian e C ≠ 0) (g : G*G=1) (a : IsSelfAdjoint G)
    (s : Gᵀ*C=C*G) (h : IsSelfAdjoint (G*K)) (k : Kᵀ*C=C*K)
    (j : (C*G).map star=C*G) (u : (C*G)*(C*G)ᵀ=1)
    (p : ∀ v : n → ℂ, 0≤(star v ⬝ᵥ K *ᵥ v).re) :
    0 ≤ pfaffian e (C*K)/pfaffian e C := by
  let f := fun t : ℝ => pfaffian e (C*(K+t • (1 : Matrix n n ℂ))) / pfaffian e C
  have b : Continuous f := ((pfaffian_continuous e).comp
    (continuous_const.mul (continuous_const.add (continuous_id.smul continuous_const)))).div_const _
  have d : f 0=pfaffian e (C*K)/pfaffian e C := by simp [f]
  rw [← d]
  refine ge_of_tendsto (b.continuousWithinAt (s:=Set.Ioi (0:ℝ))) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  refine (positive e C G (K+t • 1) c g a s ?_ ?_ j u ?_).le
  · rw [mul_add,mul_smul_comm,mul_one]
    exact h.add (by rw [IsSelfAdjoint,star_smul,star_trivial t,a])
  · rw [transpose_add,transpose_smul,transpose_one,add_mul,smul_mul_assoc,one_mul,
      mul_add,mul_smul_comm,mul_one,k]
  · intro v nv
    rw [add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,add_re,smul_re,
      smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (p v) (mul_pos ht'
      (Complex.lt_def.mp (dotProduct_star_self_pos_iff.mpr nv)).1)

/-- Half the sum of the identity and an isometry is accretive. -/
theorem accretive (V : Matrix n n ℂ) (h : star V*V=1) (v : n → ℂ) :
    0 ≤ (star v ⬝ᵥ ((1/2 : ℝ) • (1+V)) *ᵥ v).re := by
  have k := dotProduct_star_self_nonneg (v+V *ᵥ v)
  have p : star (V *ᵥ v) ⬝ᵥ (V *ᵥ v)=star v ⬝ᵥ v := by
    rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,← Matrix.star_eq_conjTranspose,h,vecMul_one]
  have q : star (V *ᵥ v) ⬝ᵥ v=star (star v ⬝ᵥ V *ᵥ v) := by
    rw [star_dotProduct]
  rw [star_add,add_dotProduct,dotProduct_add,dotProduct_add,p,q] at k
  have r := (Complex.le_def.mp k).1
  simp only [add_re,Complex.zero_re,Complex.star_def,conj_re] at r
  rw [smul_mulVec,add_mulVec,one_mulVec,dotProduct_smul,dotProduct_add,smul_re,smul_eq_mul,add_re]
  linarith

end
end Paper.Majorana
