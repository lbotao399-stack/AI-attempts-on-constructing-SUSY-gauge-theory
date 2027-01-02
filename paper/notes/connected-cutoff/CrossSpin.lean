import PlaneTransfer

/-! # Temporal projectors of the Wilson crossing

Compression from the positive half to its complement eliminates the
diagonal and spatial terms. The two temporal orientations carry opposite
spin projectors, including when their time endpoints happen to coincide.
-/
namespace Paper.Reflection
open Matrix Occupied YM.CF YM.CF.Fock
open scoped Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+}

theorem timeSide_commute_hopping (cut : Lattice N) (U : GaugeField N)
    (i : Fin 4) (hi : i ≠ 3) :
    Commute (cutM (timeSide N)) (hopping cut U i) := by
  show cutM (timeSide N) * hopping cut U i = hopping cut U i * cutM (timeSide N)
  ext p q
  simp only [cutM,Matrix.diagonal_mul,Matrix.mul_diagonal,mem_timeSide,hopping,Matrix.of_apply]
  by_cases h : p.1 + unitStep i = q.1
  · have ht : p.1 3 = q.1 3 := by
      rw [← h]
      simp [unitStep,Ne.symm hi]
    rw [ht]
    exact mul_comm _ _
  · simp only [if_neg h,mul_zero,zero_mul]

theorem cross_commuting_zero (A : FieldOp N) (ha : Commute (cutM (timeSide N)) A) :
    cutM (timeSide N)ᶜ * A * cutM (timeSide N) = 0 := by
  rw [dim_cut,sub_mul,one_mul,sub_mul,ha.eq,mul_assoc,
    (cutM_idp (timeSide N)).isIdempotentElem.eq,sub_self]

theorem cross_hopping_space (cut : Lattice N) (U : GaugeField N)
    (i : Fin 4) (hi : i ≠ 3) :
    cutM (timeSide N)ᶜ * hopping cut U i * cutM (timeSide N) = 0 ∧
    cutM (timeSide N)ᶜ * star (hopping cut U i) * cutM (timeSide N) = 0 := by
  have h := timeSide_commute_hopping cut U i hi
  refine ⟨cross_commuting_zero _ h,cross_commuting_zero _ ?_⟩
  have e := congrArg star h.eq
  simp only [star_mul,(cutM_idp (timeSide N)).isSelfAdjoint.star_eq] at e
  exact e.symm

private theorem cross_spin_algebra (G A B C : FieldOp N) (r : ℝ) :
    G * (-(r • (B+C)) + A * (r • (B-C))) =
      -(G * (r • (1-A)) * B) + -(G * (r • (1+A)) * C) := by
  simp only [mul_add,mul_sub,smul_add,smul_sub,add_mul,sub_mul,mul_neg,smul_mul_assoc,
    mul_smul_comm,mul_one,mul_assoc]
  abel

theorem cross_wilson (cut : Lattice N) (U : GaugeField N) :
    let P := cutM (timeSide N)
    let Q := cutM (timeSide N)ᶜ
    let T := hopping cut U 3
    Q * hermitianWilson cut U * P =
      -(onSpin gammaFive * ((1/2:ℝ) • (1 - onSpin (gamma 3))) * (Q * T * P)) +
      -(onSpin gammaFive * ((1/2:ℝ) • (1 + onSpin (gamma 3))) * (Q * star T * P)) := by
  intro P Q T
  have hz : Q * P = 0 := by
    rw [show Q = 1 - P from dim_cut _,sub_mul,one_mul,
      show P * P = P from (cutM_idp _).isIdempotentElem.eq,sub_self]
  have hs (A : Op (Fin 4)) (B : FieldOp N) : Q * (onSpin A * B) * P =
      onSpin A * (Q * B * P) := by
    have hq : Commute Q (onSpin A) := by
      apply cutM_time_commute
      intro p q h
      rw [Finset.mem_compl,Finset.mem_compl,mem_timeSide,mem_timeSide,h]
    rw [← mul_assoc Q,hq.eq]
    simp only [mul_assoc]
  let F := fun i => (1 - (1/2:ℝ) • (hopping cut U i + star (hopping cut U i))) +
    onSpin (gamma i) * ((1/2:ℝ) • (hopping cut U i - star (hopping cut U i)))
  have hf (i : Fin 4) :
      Q * F i * P =
        -((1/2:ℝ) • (Q * hopping cut U i * P + Q * star (hopping cut U i) * P)) +
          onSpin (gamma i) * ((1/2:ℝ) •
            (Q * hopping cut U i * P - Q * star (hopping cut U i) * P)) := by
    unfold F
    rw [mul_add,add_mul,hs,mul_sub,sub_mul,mul_one,hz,zero_sub]
    simp only [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,mul_sub,sub_mul]
  have he : (∑ i, Q * F i * P) = Q * F 3 * P := by
    refine Finset.sum_eq_single_of_mem 3 (Finset.mem_univ _) ?_
    intro i _ hi
    obtain ⟨h₁,h₂⟩ := cross_hopping_space cut U i hi
    rw [hf i,h₁,h₂]
    simp
  rw [hermitianWilson,hs]
  change onSpin gammaFive * (Q * (-1 + ∑ i, F i) * P) = _
  rw [mul_add,add_mul,mul_neg,mul_one,neg_mul,hz,neg_zero,zero_add,
    Finset.mul_sum,Finset.sum_mul,he,hf 3]
  exact cross_spin_algebra _ _ _ _ _

end
end Paper.Reflection
