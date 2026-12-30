import Paper.Semidefinite

/-! # The two determinants in the auxiliary vacuum

A principal compression by whole spin pairs stays positive. A matrix
built from two different interiors need not be Hermitian. Commutation
with the antiunitary structure is enough for its determinant to be
nonnegative, even at a singular matrix. -/

namespace Paper.Entry
open Matrix
open scoped ComplexOrder
noncomputable section
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

theorem pair_laws (e : ι × Bool ≃ n) :
    (pairing e)ᵀ = -pairing e ∧ (pairing e).map star = pairing e ∧
    pairing e * (pairing e)ᵀ = 1 := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    obtain ⟨⟨k,x⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨l,y⟩,rfl⟩ := e.surjective j
    by_cases h : k = l <;> cases x <;> cases y <;> simp [pairing_apply,h,Ne.symm]
  · ext i j
    simp only [map_apply,pairing,of_apply]
    split_ifs <;> simp
  · ext i j
    obtain ⟨⟨k,x⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨l,y⟩,rfl⟩ := e.surjective j
    rw [Matrix.mul_apply,← e.sum_comp,Fintype.sum_prod_type]
    simp only [transpose_apply,pairing_apply,Fintype.sum_bool]
    by_cases h : k = l
    · subst l
      cases x <;> cases y <;> simp
    · cases x <;> cases y <;> simp [h]

/-- The ratio uses the same permutation order in numerator and denominator.
Apply it on the chosen whole pairs, including the empty selection. -/
theorem coefficient (e : ι × Bool ≃ n) (E : Matrix n n ℂ)
    (p : E.PosDef) (h : E * pairing e = pairing e * E.map star) :
    0 < pfaffian e (E * pairing e) / pfaffian e (pairing e) ∧
    (pfaffian e (E * pairing e) / pfaffian e (pairing e)) ^ 2 = E.det := by
  have d : E.map star = Eᵀ := by
    ext i j
    exact congrArg (fun M : Matrix n n ℂ => M j i) p.isHermitian.eq
  rw [d] at h
  obtain ⟨_,a,b⟩ := pair_laws e
  have t : Eᵀᵀ * pairing e = pairing e * Eᵀ := by rwa [transpose_transpose]
  have s : IsSelfAdjoint (1 * Eᵀ) := by rw [one_mul]; exact p.transpose.isHermitian
  rw [h]
  constructor
  · refine Majorana.positive e _ 1 Eᵀ (pfaffian_pairing e) (one_mul _) (.one _)
      (by simp) s t (by rwa [mul_one]) (by rwa [mul_one]) ?_
    exact fun _ hv => (Complex.lt_def.mp (p.transpose.dotProduct_mulVec_pos hv)).1
  · rw [Majorana.square e _ 1 Eᵀ (pfaffian_pairing e) (one_mul _) (.one _)
      (by simp) s t,det_transpose]

/-- The mixed matrix can be singular and nonnormal. -/
theorem mixed_det (e : ι × Bool ≃ n) (K : Matrix n n ℂ)
    (h : K * pairing e = pairing e * K.map star) :
    0 ≤ K.det := by
  let J := pairing e
  obtain ⟨a,b,c⟩ := pair_laws e
  let M := (Kᵀ)ᴴ * Kᵀ
  have p : M.PosSemidef := posSemidef_conjTranspose_mul_self _
  have d : J * M = K * J * Kᵀ := by
    rw [show K * J = J * K.map star from h, mul_assoc]
    rfl
  have t : Mᵀ * J = J * M := by
    have r := congrArg Matrix.transpose d
    simp only [transpose_mul,transpose_transpose,show Jᵀ = -J from a,neg_mul,mul_neg,
      ← mul_assoc, neg_inj] at r
    exact r.trans d.symm
  have q : 0 ≤ pfaffian e (J*M) / pfaffian e J := by
    refine Majorana.nonnegative e J 1 M (pfaffian_pairing e) (one_mul _) (.one _) (by simp)
      (by rw [one_mul]; exact p.isHermitian) t (by rwa [mul_one]) (by rwa [mul_one]) ?_
    exact fun v => (Complex.le_def.mp (p.dotProduct_mulVec_nonneg v)).1
  have z := pfaffian_congr e J Kᵀ
  rw [transpose_transpose,det_transpose] at z
  rwa [d,z,mul_div_cancel_right₀ _ (pfaffian_pairing e)] at q

end
end Paper.Entry
