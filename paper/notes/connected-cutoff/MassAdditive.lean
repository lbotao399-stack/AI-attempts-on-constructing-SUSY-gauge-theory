import MassSpectrum

/-! # The additive mass in the original oriented Pfaffian

The homogeneity degree counts pairs, including three colours at every
site. The scalar relates the interpolation mass to an additive source
without requiring any inverse of the massless kernel.
-/
namespace Paper.Occupied
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

theorem pfaffian_real_scale (c : ℝ) (A : FieldOp N) :
    pfaffian (pairs N) (c • A) =
      (c:ℂ)^(6*N.val^4) * pfaffian (pairs N) A := by
  have hdim : Fintype.card (Lattice N × Fin 3 × Bool) = 6*N.val^4 := by
    simp only [Lattice, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, ZMod.card]
    ring
  rw [pfaffian, pfaffian, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Matrix.smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, hdim]
  ring

/-- Both the charge term and the arbitrary pair source retain their signs. -/
theorem mass_additive_source {m : ℝ} (hm : m < 1) (J : FieldOp N) :
    gluinoIntegral cut U m ((1-m) • J) =
      ((1-m:ℝ):ℂ)^(6*N.val^4) *
        gluinoIntegral cut U 0 ((m/(1-m)) • onSpin chargeConj + J) := by
  have he : onSpin chargeConj * massive cut U m + (1-m) • J =
      (1-m) • (onSpin chargeConj * massive cut U 0 +
        ((m/(1-m)) • onSpin chargeConj + J)) := by
    have h0 : massive cut U 0 = overlap cut U := by simp [massive]
    rw [h0, massive, mul_add, mul_smul_comm, mul_one, mul_smul_comm,
      smul_add, smul_add, smul_smul, mul_div_cancel₀ _ (sub_pos.mpr hm).ne']
    abel
  rw [gluinoIntegral, gluinoIntegral, he, pfaffian_real_scale, mul_div_assoc]

theorem mass_additive {m : ℝ} (hm : m < 1) :
    gluinoIntegral cut U m 0 =
      ((1-m:ℝ):ℂ)^(6*N.val^4) *
        gluinoIntegral cut U 0 ((m/(1-m)) • onSpin chargeConj) := by
  simpa only [smul_zero, add_zero] using mass_additive_source cut U hm 0

/-- Inverse change of mass, stated for every nonnegative additive parameter. -/
theorem additive_mass {t : ℝ} (ht : 0 ≤ t) :
    gluinoIntegral cut U 0 (t • onSpin chargeConj) =
      ((1+t:ℝ):ℂ)^(6*N.val^4) * gluinoIntegral cut U (t/(1+t)) 0 := by
  have hp : 0 < 1+t := by positivity
  have h1 : (1+t)*(t/(1+t)) = t := mul_div_cancel₀ _ hp.ne'
  have h2 : (1+t)*(1-t/(1+t)) = 1 := by rw [mul_sub, mul_one, h1]; ring
  have he : onSpin chargeConj * massive cut U 0 + t • onSpin chargeConj =
      (1+t) • (onSpin chargeConj * massive cut U (t/(1+t))) := by
    have h0 : massive cut U 0 = overlap cut U := by simp [massive]
    rw [h0, massive, mul_add, mul_smul_comm, mul_one, mul_smul_comm,
      smul_add, smul_smul, smul_smul, h1, h2, one_smul, add_comm]
  rw [gluinoIntegral, gluinoIntegral, he, pfaffian_real_scale, mul_div_assoc, add_zero]

theorem additive_mass_pos (h : Regular U) {t : ℝ} (ht : 0 < t) :
    0 < gluinoIntegral cut U 0 (t • onSpin chargeConj) := by
  have hp : 0 < 1+t := by positivity
  have hm := gluino_pos cut U h (div_pos ht hp) ((div_lt_one hp).mpr (by linarith)).le
  rw [additive_mass cut U ht.le, ← Complex.ofReal_pow, Complex.eq_coe_norm_of_nonneg hm.le,
    ← Complex.ofReal_mul, Complex.zero_lt_real]
  exact mul_pos (pow_pos hp _) (norm_pos_iff.mpr hm.ne')

theorem additive_mass_nonneg (h : Regular U) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ gluinoIntegral cut U 0 (t • onSpin chargeConj) := by
  rcases ht.eq_or_lt with e | hp
  · rw [← e, zero_smul]
    exact gluino_nonneg cut U h
  exact (additive_mass_pos cut U h hp).le

theorem additive_mass_compare (h : Regular U) {t : ℝ} (ht : 0 ≤ t) :
    ((1+t:ℝ):ℂ)^(6*N.val^4) * gluinoIntegral cut U 0 0 ≤
      gluinoIntegral cut U 0 (t • onSpin chargeConj) ∧
    gluinoIntegral cut U 0 (t • onSpin chargeConj) ≤ ((1+t:ℝ):ℂ)^(6*N.val^4) := by
  have hp : 0 < 1+t := by positivity
  have hm := div_nonneg ht hp.le
  have hm1 : t/(1+t) ≤ 1 := ((div_lt_one hp).mpr (by linarith)).le
  have hv : 0 ≤ gluinoIntegral cut U (t/(1+t)) 0 := by
    rcases hm.eq_or_lt with e | p
    · rw [← e]
      exact gluino_nonneg cut U h
    exact (gluino_pos cut U h p hm1).le
  obtain ⟨lo, hi⟩ := mass_norm_mono cut U h le_rfl hm hm1
  rw [additive_mass cut U ht, Complex.eq_coe_norm_of_nonneg hv,
    Complex.eq_coe_norm_of_nonneg (gluino_nonneg cut U h), ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.real_le_real, Complex.real_le_real]
  exact ⟨mul_le_mul_of_nonneg_left lo (pow_nonneg hp.le _),
    mul_le_of_le_one_right (pow_nonneg hp.le _) hi⟩

end
end Paper.Occupied
