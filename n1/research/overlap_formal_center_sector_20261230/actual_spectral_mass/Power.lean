import Pair

/-! The normalized spectral square root as a polynomial in the raw mass m.
The half multiplicity of zero determines its first nonzero degree. -/
set_option autoImplicit false
noncomputable section
open Polynomial
open scoped ComplexOrder
namespace Actual1655.Spectral

variable {I : Type} [Fintype I]

def spectralPoly (z : I → ℂ) : Polynomial ℂ :=
  X ^ (multiplicity z 0 / 2) * ∏ a ∈ upper z,
    (C (q a : ℂ) + C (1 - (q a : ℂ)) * X^2) ^ (multiplicity z a / 2)

theorem spectralPoly_eval (z : I → ℂ) (m : ℂ) :
    eval m (spectralPoly z) = paired z m := by
  simp only [spectralPoly, paired, eval_mul, eval_pow, eval_X, eval_prod, eval_add, eval_C]

theorem paired_one (z : I → ℂ) : paired z 1 = 1 := by
  simp [paired]

/-- Coefficientwise positivity in the complex order means real and nonnegative. -/
theorem spectral_coeff (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i)) (j : ℕ) :
    ((spectralPoly z).coeff j).im = 0 ∧ 0 ≤ ((spectralPoly z).coeff j).re := by
  let P (p : Polynomial ℂ) : Prop := ∀ n, 0 ≤ p.coeff n
  have mult : ∀ p r, P p → P r → P (p*r) := by
    intro p r hp hr n
    rw [coeff_mul]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i.1) (hr i.2))
  have mon (k : ℕ) : P (X^k) := by
    intro n
    rw [coeff_X_pow]
    split <;> simp
  have unit : P 1 := by simpa using mon 0
  have power (p : Polynomial ℂ) (hp : P p) (k : ℕ) : P (p^k) := by
    induction k with
    | zero => simpa using unit
    | succ k ih => rw [pow_succ]; exact mult _ _ ih hp
  have h : P (spectralPoly z) := by
    refine mult _ _ (mon _) (Finset.prod_induction _ P mult unit ?_)
    intro a ha
    obtain ⟨h0,h1⟩ := upper_q z hcir ha
    have hq : 0 ≤ (q a : ℂ) := Complex.zero_le_real.mpr h0.le
    have hr : 0 ≤ 1 - (q a : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.zero_le_real]
      exact sub_nonneg.mpr h1.le
    apply power
    intro n
    rw [coeff_add, coeff_C, coeff_C_mul_X_pow]
    refine add_nonneg ?_ ?_
    · split
      · exact hq
      · exact le_rfl
    · split
      · exact hr
      · exact le_rfl
  exact ⟨(Complex.nonneg_iff.mp (h j)).2.symm, (Complex.nonneg_iff.mp (h j)).1⟩

theorem spectral_below (z : I → ℂ) (j : ℕ) (hj : j < multiplicity z 0 / 2) :
    (spectralPoly z).coeff j = 0 := by
  rw [spectralPoly, coeff_X_pow_mul', if_neg hj.not_ge]

theorem spectral_parity (z : I → ℂ) (j : ℕ)
    (hj : j % 2 ≠ (multiplicity z 0 / 2) % 2) : (spectralPoly z).coeff j = 0 := by
  let p := ∏ a ∈ upper z, (C (q a : ℂ) + C (1 - (q a : ℂ)) * X) ^ (multiplicity z a / 2)
  have he : spectralPoly z = X ^ (multiplicity z 0 / 2) * expand ℂ 2 p := by
    simp only [spectralPoly, p, map_prod, map_pow, map_add, map_mul, expand_C, expand_X]
  rw [he, coeff_X_pow_mul']
  split
  · rw [coeff_expand (by decide : 0 < 2), if_neg (by omega)]
  · rfl

theorem spectral_lead (z : I → ℂ) :
    (spectralPoly z).coeff (multiplicity z 0 / 2) =
      ∏ a ∈ upper z, (q a : ℂ) ^ (multiplicity z a / 2) := by
  rw [spectralPoly, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero]
  simp [eval_prod]

theorem spectral_lead_pos (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i)) :
    0 < ((spectralPoly z).coeff (multiplicity z 0 / 2)).re := by
  rw [spectral_lead]
  exact (Complex.pos_iff.mp (Finset.prod_pos (fun a ha =>
    pow_pos (Complex.zero_lt_real.mpr (upper_q z hcir ha).1) _))).1

theorem spectral_lead_iff (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (j : ℕ) (hj : j ≤ multiplicity z 0 / 2) :
    0 < ((spectralPoly z).coeff j).re ↔ j = multiplicity z 0 / 2 := by
  rcases hj.eq_or_lt with h | h
  · rw [h]
    exact iff_of_true (spectral_lead_pos z hcir) rfl
  · rw [spectral_below z j h]
    simp [h.ne]

theorem paired_real (z : I → ℂ) (m : ℝ) :
    paired z (m : ℂ) =
      ((m ^ (multiplicity z 0 / 2) * ∏ a ∈ upper z,
        (q a + (1 - q a) * m^2) ^ (multiplicity z a / 2) : ℝ) : ℂ) := by
  unfold paired
  push_cast
  rfl

theorem paired_interval (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (m : ℝ) (hm : 0 ≤ m) (h1 : m ≤ 1) :
    (paired z (m : ℂ)).im = 0 ∧ 0 ≤ (paired z (m : ℂ)).re ∧ (paired z (m : ℂ)).re ≤ 1 := by
  rw [paired_real, Complex.ofReal_im, Complex.ofReal_re]
  have hp (a : ℂ) (ha : a ∈ upper z) : 0 ≤ q a + (1 - q a) * m^2 := by
    obtain ⟨h0,hq⟩ := upper_q z hcir ha
    exact add_nonneg h0.le (mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg _))
  have hl (a : ℂ) (ha : a ∈ upper z) : q a + (1 - q a) * m^2 ≤ 1 := by
    have hq := (upper_q z hcir ha).2
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n:=2) hm h1) (sub_nonneg.mpr hq.le)]
  have hp' (a : ℂ) (ha : a ∈ upper z) := pow_nonneg (hp a ha) (multiplicity z a / 2)
  exact ⟨rfl, mul_nonneg (pow_nonneg hm _) (Finset.prod_nonneg hp'),
    mul_le_one₀ (pow_le_one₀ hm h1) (Finset.prod_nonneg hp')
      (Finset.prod_le_one hp' (fun a ha => pow_le_one₀ (hp a ha) (hl a ha)))⟩

theorem paired_pos_of_pos (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (m : ℝ) (hm : 0 < m) : 0 < (paired z (m : ℂ)).re := by
  rw [paired_real, Complex.ofReal_re]
  refine mul_pos (pow_pos hm _) (Finset.prod_pos fun a ha => pow_pos ?_ _)
  obtain ⟨h0,hq⟩ := upper_q z hcir ha
  exact add_pos_of_pos_of_nonneg h0 (mul_nonneg (sub_nonneg.mpr hq.le) (sq_nonneg _))

theorem paired_pos (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (m : ℝ) (hm : 0 < m) (_h1 : m ≤ 1) : 0 < (paired z (m : ℂ)).re :=
  paired_pos_of_pos z hcir m hm

#print axioms spectralPoly_eval
#print axioms paired_one
#print axioms spectral_coeff
#print axioms spectral_below
#print axioms spectral_parity
#print axioms spectral_lead
#print axioms spectral_lead_pos
#print axioms spectral_lead_iff
#print axioms paired_real
#print axioms paired_interval
#print axioms paired_pos_of_pos
#print axioms paired_pos
end Actual1655.Spectral
