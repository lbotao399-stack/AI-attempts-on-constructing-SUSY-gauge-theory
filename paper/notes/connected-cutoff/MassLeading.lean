import AxialSelection

/-! Factor out every exact zero mode, including accidental zeros inside a fixed
index sector, before estimating the growth by the first two surviving powers. -/
namespace Paper.Occupied
open Polynomial
noncomputable section

private structure LeadingBound (Q : Polynomial ℝ) : Prop where
  pos : 0 < Q.eval 0
  nonneg : ∀ j, 0 ≤ Q.coeff j
  step : ∀ j : ℕ, ((j:ℝ)+1) * Q.coeff (2*(j+1)) * Q.eval 0 ≤
    Q.coeff 2 * Q.coeff (2*j)
  exp : ∀ x : ℝ, 0 ≤ x →
    Q.eval x ≤ Q.eval 0 * Real.exp (x^2 * Q.coeff 2 / Q.eval 0)

private theorem leading_mul {Q : Polynomial ℝ} (h : LeadingBound Q)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    LeadingBound ((C d + C (1-d)*X^2) * Q) := by
  let A := (C d + C (1-d)*X^2) * Q
  have ha : A.eval 0 = d * Q.eval 0 := by simp [A]
  have hb : A.coeff 2 = d * Q.coeff 2 + (1-d) * Q.eval 0 := by
    unfold A
    rw [add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    simp [coeff_zero_eq_eval_zero]
  change LeadingBound A
  refine ⟨ha.trans_gt (mul_pos hd h.pos), ?_, ?_, fun x hx => ?_⟩
  · intro j
    unfold A
    rw [add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_X_pow_mul']
    exact add_nonneg (mul_nonneg hd.le (h.nonneg _))
      (mul_nonneg (sub_nonneg.mpr hd') (ite_nonneg (h.nonneg _) le_rfl))
  · intro j
    have hc (k : ℕ) : A.coeff (2*(k+1)) =
        d * Q.coeff (2*(k+1)) + (1-d) * Q.coeff (2*k) := by
      unfold A
      rw [add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,Nat.mul_succ,
        coeff_X_pow_mul]
    cases j with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ k =>
      rw [ha,hb,hc (k+1),hc k,Nat.cast_succ]
      have h₁ := mul_le_mul_of_nonneg_left (h.step (k+1)) (sq_nonneg d)
      rw [Nat.cast_succ] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (h.step k)
        (mul_nonneg hd.le (sub_nonneg.mpr hd'))
      have h₃ := mul_nonneg (sq_nonneg (1-d)) (mul_nonneg h.pos.le (h.nonneg (2*k)))
      linarith only [h₁,h₂,h₃]
  have he : x^2 * A.coeff 2 / A.eval 0 = (1-d)*x^2/d + x^2 * Q.coeff 2 / Q.eval 0 := by
    rw [ha,hb]
    have h0 := h.pos
    field_simp
    ring
  have hp : d + (1-d)*x^2 ≤ d * Real.exp ((1-d)*x^2/d) := by
    have hk := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((1-d)*x^2/d)) hd.le
    rwa [mul_add,mul_div_cancel₀ _ hd.ne',mul_one,add_comm] at hk
  rw [he,ha,Real.exp_add,mul_mul_mul_comm]
  unfold A
  rw [eval_mul,eval_add,eval_C,eval_mul,eval_C,eval_pow,eval_X]
  calc
    _ ≤ (d + (1-d)*x^2) * (Q.eval 0 * Real.exp (x^2 * Q.coeff 2 / Q.eval 0)) :=
      mul_le_mul_of_nonneg_left (h.exp x hx)
        (add_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hd') (sq_nonneg _)))
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (mul_pos h.pos (Real.exp_pos _)).le

private theorem leading_factorization (P : Polynomial ℝ) (h1 : P.eval 1 = 1)
    (h : ∀ q : Polynomial ℝ, Irreducible q → q ∣ P → q.eval 1 = 1 →
      q = X ∨ ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ q = C d + C (1-d)*X^2) :
    ∃ (j : ℕ) (Q : Polynomial ℝ), P = X^j * Q ∧ LeadingBound Q := by
  have hn {A : Polynomial ℝ} (ha : A ∣ P) : A.eval 1 ≠ 0 := by
    intro h0
    exact one_ne_zero (h1.symm.trans (eval_eq_zero_of_dvd_of_eval_eq_zero ha h0))
  have aux (A : Polynomial ℝ) : A ∣ P →
      ∃ (j : ℕ) (Q : Polynomial ℝ), A * C (A.eval 1)⁻¹ = X^j * Q ∧ LeadingBound Q := by
    induction A using WfDvdMonoid.induction_on_irreducible with
    | zero => intro ha; exact (hn ha (by simp)).elim
    | unit u hu =>
      intro hd
      have he := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
      have e : u * C (u.eval 1)⁻¹ = 1 := by
        have h0 := hn hd
        rw [he,eval_C] at h0
        rw [he,eval_C,← map_mul,mul_inv_cancel₀ h0,map_one]
      refine ⟨0,1,by simp [e],by simp,?_,?_,?_⟩
      · intro j; rw [coeff_one]; exact ite_nonneg zero_le_one le_rfl
      · intro j
        simp [coeff_one]
      · intro x _; simp [coeff_one]
    | mul a i _ hi ih =>
      intro hd
      have hid := dvd_trans (dvd_mul_right i a) hd
      have hi1 := hn hid
      let S := i * C (i.eval 1)⁻¹
      have hs : Irreducible S :=
        (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hi1)))).mpr hi
      have hsd : S ∣ P := by
        exact (associated_mul_unit_right i _ (isUnit_C.mpr
          (isUnit_iff_ne_zero.mpr (inv_ne_zero hi1)))).dvd_iff_dvd_left.mp hid
      have hs1 : S.eval 1 = 1 := by
        rw [show S = _ from rfl,eval_mul,eval_C,mul_inv_cancel₀ hi1]
      obtain ⟨j,Q,hq,hb⟩ := ih (dvd_trans (dvd_mul_left a i) hd)
      rw [eval_mul,mul_inv,map_mul,mul_mul_mul_comm,hq]
      change ∃ k R, S * (X^j * Q) = X^k * R ∧ LeadingBound R
      rcases h S hs hsd hs1 with he | ⟨d,hd0,hd1,he⟩
      · exact ⟨j+1,Q,by rw [he,pow_succ',mul_assoc],hb⟩
      rcases hd0.eq_or_lt with heq | hpos
      · subst d
        exact ⟨2+j,Q,by simp [he,pow_add,mul_assoc],hb⟩
      · exact ⟨j,S * Q,mul_left_comm _ _ _,by rw [he]; exact leading_mul hb hpos hd1⟩
  simpa only [h1,inv_one,map_one,mul_one] using aux P dvd_rfl

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

private theorem massPoly_leading_form (hu : Regular U) :
    ∃ (d : ℕ) (Q : Polynomial ℝ), massPoly cut U = X^d * Q ∧ LeadingBound Q := by
  have h1 : (massPoly cut U).eval 1 = 1 := (mass_polynomial cut U).choose_spec.1
  obtain ⟨x,h0,hx,he⟩ := mass_polynomial_spectrum cut U hu (massPoly_eval cut U)
  have hf (q : Polynomial ℝ) (hq : Irreducible q) (hd : q ∣ massPoly cut U)
      (hq1 : q.eval 1 = 1) :
      q = X ∨ ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ q = C d + C (1-d)*X^2 := by
    have hi := dvd_pow hd (show 4 ≠ 0 by decide)
    change q ∣ (massPoly cut U)^4 at hi
    rw [he] at hi
    obtain ⟨i,_,hqi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hi
    exact (mass_factor_eq (h0 i) (hx i) hq hqi hq1).imp_right
      fun e => ⟨x i,h0 i,hx i,e⟩
  exact leading_factorization _ h1 hf

/-- The exponent is the actual order of vanishing. It is not inferred merely
from the topological charge. -/
theorem massPoly_leading_exp (hu : Regular U) :
    ∃ d : ℕ, (∀ j < d, (massPoly cut U).coeff j = 0) ∧ 0 < (massPoly cut U).coeff d ∧
      ∀ m : ℝ, 0 ≤ m → (massPoly cut U).eval m ≤
        m^d * (massPoly cut U).coeff d *
          Real.exp (m^2 * (massPoly cut U).coeff (d+2) / (massPoly cut U).coeff d) := by
  obtain ⟨d,Q,e,hQ⟩ := massPoly_leading_form cut U hu
  have ha : (massPoly cut U).coeff d = Q.eval 0 := by
    rw [e,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  have hb : (massPoly cut U).coeff (d+2) = Q.coeff 2 := by
    rw [e,Nat.add_comm d 2,coeff_X_pow_mul]
  refine ⟨d,fun j hj => ?_,ha.trans_gt hQ.pos,fun m hm => ?_⟩
  · rw [e,coeff_X_pow_mul',if_neg (not_le.mpr hj)]
  · rw [ha,hb,e,eval_mul,eval_pow,eval_X,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ.exp m hm) (pow_nonneg hm d)


theorem massPoly_exp_of_leading (hu : Regular U) {d : ℕ}
    (hz : ∀ j < d, (massPoly cut U).coeff j = 0) (hd : 0 < (massPoly cut U).coeff d)
    {m : ℝ} (hm : 0 ≤ m) :
    (massPoly cut U).eval m ≤ m^d * (massPoly cut U).coeff d *
      Real.exp (m^2 * (massPoly cut U).coeff (d+2) / (massPoly cut U).coeff d) := by
  obtain ⟨e,he,hp,h⟩ := massPoly_leading_exp cut U hu
  have hd' : d = e := le_antisymm
    (le_of_not_gt fun hlt => hp.ne' (hz e hlt)) (le_of_not_gt fun hlt => hd.ne' (he d hlt))
  exact hd' ▸ h m hm

theorem massPoly_exp_of_vacuum (hu : Regular U) (h0 : 0 < (massPoly cut U).eval 0)
    {m : ℝ} (hm : 0 ≤ m) :
    (massPoly cut U).eval m ≤ (massPoly cut U).eval 0 *
      Real.exp (m^2 * (massPoly cut U).coeff 2 / (massPoly cut U).eval 0) := by
  rw [← coeff_zero_eq_eval_zero] at h0
  simpa only [pow_zero,one_mul,coeff_zero_eq_eval_zero] using
    massPoly_exp_of_leading cut U hu (fun j hj => absurd hj (Nat.not_lt_zero j)) h0 hm

/-- At index 4k there are 2|k| required powers. Any additional exact
zero modes give further pairs of powers. -/
theorem massPoly_sector_exp (hu : Regular U) {k : ℤ}
    (hk : latticeIndex cut U = 4*k) :
    ∃ r : ℕ, let d := 2*(k.natAbs + r)
             (∀ j < d, (massPoly cut U).coeff j = 0) ∧ 0 < (massPoly cut U).coeff d ∧
             ∀ m : ℝ, 0 ≤ m → (massPoly cut U).eval m ≤
               m^d * (massPoly cut U).coeff d *
                 Real.exp (m^2 * (massPoly cut U).coeff (d+2) / (massPoly cut U).coeff d) := by
  obtain ⟨d,hz,hd,h⟩ := massPoly_leading_exp cut U hu
  obtain ⟨l,hl,he⟩ := axial_mass_support cut U hu d hd.ne'
  rw [hk] at he
  have hh : 4*k = 2*((d:ℤ) - 2*l) := by exact_mod_cast he
  have e : 2*(k.natAbs + (d/2-k.natAbs)) = d := by omega
  refine ⟨d/2-k.natAbs,?_⟩
  dsimp only
  rw [e]
  exact ⟨hz,hd,h⟩


/-- Coefficientwise bound after the actual zero modes have been factored out. -/
theorem massPoly_leading_step (hu : Regular U) {d : ℕ}
    (hz : ∀ j < d, (massPoly cut U).coeff j = 0) (hd : 0 < (massPoly cut U).coeff d)
    (j : ℕ) :
    ((j:ℝ)+1) * (massPoly cut U).coeff (d+2*(j+1)) * (massPoly cut U).coeff d ≤
      (massPoly cut U).coeff (d+2) * (massPoly cut U).coeff (d+2*j) := by
  obtain ⟨e,Q,hQ,h⟩ := massPoly_leading_form cut U hu
  have he : (massPoly cut U).coeff e = Q.eval 0 := by
    rw [hQ,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
  have eq : d = e := by
    rcases lt_trichotomy d e with hl|hl|hl
    · exfalso
      apply hd.ne'
      rw [hQ,coeff_X_pow_mul',if_neg (not_le.mpr hl)]
    · exact hl
    · exact (h.pos.ne' (he.symm.trans (hz e hl))).elim
  subst d
  have ha (n : ℕ) : (massPoly cut U).coeff (e + n) = Q.coeff n := by
    rw [hQ,Nat.add_comm,coeff_X_pow_mul]
  rw [he,ha,ha,ha]
  exact h.step j

theorem massPoly_leading_factorial (hu : Regular U) {d : ℕ}
    (hz : ∀ j < d, (massPoly cut U).coeff j = 0) (hd : 0 < (massPoly cut U).coeff d)
    (j : ℕ) :
    (j.factorial:ℝ) * (massPoly cut U).coeff (d+2*j) * ((massPoly cut U).coeff d)^j ≤
      (massPoly cut U).coeff d * ((massPoly cut U).coeff (d+2))^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := massPoly_leading_step cut U hu hz hd j
    have ht := mul_le_mul_of_nonneg_left h
      (mul_nonneg (Nat.cast_nonneg j.factorial) (pow_nonneg hd.le j))
    have hk := mul_le_mul_of_nonneg_left ih (massPoly_nonneg cut U hu (d+2))
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,pow_succ]
    linarith only [ht,hk]

end
end Paper.Occupied
