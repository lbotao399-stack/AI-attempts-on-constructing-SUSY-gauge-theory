import TargetReconstruction.Twisted.Hopping

/-! Following Paper/Symmetry.lean, we prove the transpose and conjugation
identities for the periodic overlap. Hermiticity lets both use the same
intertwining identity for the Wilson matrix. -/

namespace TargetReconstruction
open Matrix Paper
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+} (U : GaugeField N)

private lemma periodic_transpose (i : Fin 4) :
    (periodicHopping U i)ᵀ = star (periodicHopping U i) := by
  have e : (periodicHopping U i).map star = periodicHopping U i := by
    ext ⟨x,s,a⟩ ⟨y,t,b⟩
    have r : (starRingEnd ℂ) (adjoint (U (x,i)) a b) = adjoint (U (x,i)) a b :=
      adjoint_real _ _ _
    simp only [periodicHopping, Matrix.map_apply, Matrix.of_apply]
    by_cases e : s = t <;> split_ifs <;> simp [Matrix.one_apply, e, r]
  conv_rhs => rw [← e]
  ext p q
  simp

private lemma periodic_star_transpose (i : Fin 4) :
    (star (periodicHopping U i))ᵀ = periodicHopping U i := by
  rw [← periodic_transpose, transpose_transpose]

private lemma spin_periodic_star (A : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 4) :
    onSpin A * star (periodicHopping U i) = star (periodicHopping U i) * onSpin A := by
  have e := congrArg transpose (spin_periodicHopping U Aᵀ i)
  simpa [transpose_mul, spin_transpose, periodic_transpose] using e.symm

private lemma periodicWilson_transpose :
    (periodicWilson U)ᵀ * onSpin chargeConj = onSpin chargeConj * periodicWilson U := by
  unfold periodicWilson
  simp only [transpose_add, transpose_neg, transpose_one, transpose_sum, transpose_sub,
    transpose_smul, transpose_mul, periodic_transpose, periodic_star_transpose, spin_transpose,
    add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      add_mul, mul_add, spin_periodicHopping, spin_periodic_star]
    module
  · rw [mul_assoc, spin_mul, gamma_charge, spin_neg, ← mul_assoc, spin_mul]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_neg,
      spin_periodicHopping, spin_periodic_star]
    module

private lemma kernel_transpose :
    (onSpin gammaFive * periodicWilson U)ᵀ * (onSpin gammaFive * onSpin chargeConj) =
      (onSpin gammaFive * onSpin chargeConj) * (onSpin gammaFive * periodicWilson U) := by
  rw [transpose_mul, spin_transpose, five_transpose, mul_assoc,
    ← mul_assoc (onSpin gammaFive) (onSpin gammaFive), spin_mul, five_sq, spin_one,
    one_mul, periodicWilson_transpose, spin_mul, five_charge, ← mul_assoc, spin_mul,
    mul_assoc chargeConj, five_sq, mul_one]

lemma periodicOverlap_transpose (h : Paper.Regular U) :
    (periodicOverlap U)ᵀ * onSpin chargeConj = onSpin chargeConj * periodicOverlap U := by
  obtain ⟨p,hp⟩ := cfc_is_polynomial _ (periodic_self U h) Real.sign
  have b := intertwine_aeval (kernel_transpose U) p
  unfold periodicOverlap
  rw [hp, transpose_smul, transpose_add, transpose_one, transpose_mul, transpose_aeval,
    spin_transpose, five_transpose, smul_mul_assoc, add_mul, one_mul, mul_assoc, b,
    mul_smul_comm, mul_add, mul_one, ← mul_assoc, spin_mul, spin_mul, five_charge]

private lemma five_charge_real : gammaFive * chargeConj = realForm := by
  ext s t
  fin_cases s <;> fin_cases t <;> simp [gammaFive, chargeConj, realForm,
    Matrix.mul_apply, Fin.sum_univ_four]

lemma periodicOverlap_conj (h : Paper.Regular U) :
    onSpin realForm * (periodicOverlap U).map star = periodicOverlap U * onSpin realForm := by
  let H := onSpin gammaFive * periodicWilson U
  have ht : H.map star = Hᵀ := by
    have hs : star H = H := periodic_self U h
    exact congrArg transpose hs
  have k : H.map star * onSpin realForm = onSpin realForm * H := by
    rw [ht, ← five_charge_real, ← spin_mul]
    exact kernel_transpose U
  have sq : onSpin (N:=N) realForm * onSpin realForm = -1 := by
    have skew : realFormᵀ = -realForm := by
      rw [← five_charge_real, transpose_mul, five_transpose, charge_skew, neg_mul, five_charge]
    have a := real_unit
    rw [skew, neg_mul, neg_eq_iff_eq_neg] at a
    rw [spin_mul, a, spin_neg, spin_one]
  have a : H * onSpin realForm = onSpin realForm * H.map star := by
    have e := congrArg (fun X => onSpin realForm * X * onSpin realForm) k
    simpa only [← mul_assoc, sq, neg_mul, one_mul, mul_assoc (onSpin realForm * H.map star),
      mul_neg, mul_one, neg_inj] using e.symm
  obtain ⟨p,hp⟩ := cfc_is_polynomial H (periodic_self U h) Real.sign
  have b := intertwine_aeval a p
  have m : ∀ A B : FieldOp N, (A*B).map star = A.map star * B.map star :=
    fun A B => (starRingEnd ℂ).mapMatrix.map_mul A B
  unfold periodicOverlap
  rw [hp, conj_half, m, spin_conj, five_conj, conj_aeval, mul_smul_comm, mul_add, mul_one,
    ← mul_assoc, spin_mul, five_real, ← spin_mul, mul_assoc, ← b, smul_mul_assoc,
    add_mul, one_mul, mul_assoc]

end TargetReconstruction
