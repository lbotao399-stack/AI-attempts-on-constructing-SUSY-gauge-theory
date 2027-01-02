import MassLaw

/-! # An all-order bound by the second coefficient before averaging

A polynomial inequality with no division by the massless Pfaffian.
The factor X is allowed, even when it has high multiplicity.
-/
namespace Paper.Occupied
open Polynomial
noncomputable section

private theorem normalized_second (P : Polynomial ℝ) (h1 : P.eval 1 = 1)
    (h : ∀ q : Polynomial ℝ, Irreducible q → q ∣ P → q.eval 1 = 1 →
      (∀ j, 0 ≤ q.coeff j) ∧ (q = X ∨
        ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ q = C d + C (1-d)*X^2)) (m : ℝ) (hm : 0 ≤ m) :
    (∀ j, 0 ≤ P.coeff j) ∧
    P.eval 0 * (P.eval m - P.eval 0) ≤ m^2 * P.eval m * P.coeff 2 := by
  by_cases he : P.natDegree = 0
  · have hp := eq_C_of_natDegree_eq_zero he
    rw [hp,eval_C] at h1
    rw [hp,h1,map_one]
    constructor
    · intro j
      simp [coeff_one]
      split <;> simp
    · simp [coeff_one]
  have hp : P ≠ 0 := by
    intro e
    simp [e] at h1
  obtain ⟨q,hq,r,hr⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu : IsUnit P => he (natDegree_eq_zero_of_isUnit hu)) hp
  have hv : q.eval 1 * r.eval 1 = 1 := by rwa [hr,eval_mul] at h1
  have hn : q.eval 1 ≠ 0 := left_ne_zero_of_mul (ne_zero_of_eq_one hv)
  let s := q * C (q.eval 1)⁻¹
  let t := C (q.eval 1) * r
  have hst : P = s*t := by
    unfold s t
    rw [mul_assoc,← mul_assoc (C _),← map_mul,inv_mul_cancel₀ hn,map_one,one_mul,hr]
  have hs : Irreducible s :=
    (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hn)))).mpr hq
  have hs1 : s.eval 1 = 1 := by
    unfold s
    rw [eval_mul,eval_C,mul_inv_cancel₀ hn]
  have ht1 : t.eval 1 = 1 := by
    unfold t
    rw [eval_mul,eval_C,hv]
  have hlt : t.natDegree < P.natDegree := by
    have ht : t ≠ 0 := by
      intro e
      simp [e] at ht1
    rw [hst,natDegree_mul hs.ne_zero ht]
    exact Nat.lt_add_of_pos_left (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hs))
  have hs' := h s hs ⟨t,hst⟩ hs1
  have ht' := normalized_second t ht1 (fun p hi hd =>
    h p hi (hd.trans (by rw [hst]; exact dvd_mul_left t s : t ∣ P))) m hm
  have hpos (j : ℕ) : 0 ≤ P.coeff j := by
    rw [hst,coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hs'.1 _) (ht'.1 _)
  refine ⟨hpos,?_⟩
  have hv0 : 0 ≤ t.eval m := by
    rw [eval_eq_sum_range]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ht'.1 j) (pow_nonneg hm j)
  rcases hs'.2 with e | ⟨d,hd,hd',e⟩
  · have hpm : 0 ≤ P.eval m := by rw [hst,e,eval_mul,eval_X]; exact mul_nonneg hm hv0
    have hp0 : P.eval 0 = 0 := by rw [hst,e,eval_mul,eval_X,zero_mul]
    rw [hp0,zero_mul]
    exact mul_nonneg (mul_nonneg (sq_nonneg m) hpm) (hpos _)
  have hh (x : ℝ) : P.eval x = (d + (1-d)*x^2)*t.eval x := by
    rw [hst,e,eval_mul,eval_add,eval_C,eval_mul,eval_C,eval_pow,eval_X]
  have hj : P.coeff 2 = d*t.coeff 2 + (1-d)*t.eval 0 := by
    rw [hst,e,add_mul,coeff_add,coeff_C_mul,mul_assoc,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul']
    simp [coeff_zero_eq_eval_zero]
  rw [hh 0,hh m,hj]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  have hb := mul_le_mul_of_nonneg_left ht'.2 (sq_nonneg d)
  have hc := sub_nonneg.mpr hd'
  have hu : 0 ≤ t.eval 0 := by rw [← coeff_zero_eq_eval_zero]; exact ht'.1 _
  have hw : 0 ≤ (1-d)*m^2*(m^2*t.eval m)*(d*t.coeff 2 + (1-d)*t.eval 0) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc (sq_nonneg m)) (mul_nonneg (sq_nonneg m) hv0))
      (add_nonneg (mul_nonneg hd (ht'.1 _)) (mul_nonneg hc hu))
  linarith only [hb,hw]
termination_by P.natDegree

theorem massPoly_second {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    {m : ℝ} (hm : 0 ≤ m) :
    (massPoly cut U).eval 0 * ((massPoly cut U).eval m - (massPoly cut U).eval 0) ≤
      m^2 * (massPoly cut U).eval m * (massPoly cut U).coeff 2 := by
  obtain ⟨d,h0,h1,e⟩ := mass_polynomial_spectrum cut U h (massPoly_eval cut U)
  refine (normalized_second _ (mass_polynomial cut U).choose_spec.1 ?_ m hm).2
  intro q hq hd hq1
  have hf := dvd_pow hd (show 4 ≠ 0 by decide)
  change q ∣ (massPoly cut U)^4 at hf
  rw [e] at hf
  obtain ⟨i,_,hi⟩ := (hq.prime.dvd_finsetProd_iff _).mp hf
  refine ⟨mass_factor (h0 i) (h1 i) hq hi hq1,?_⟩
  exact (mass_factor_eq (h0 i) (h1 i) hq hi hq1).imp_right fun e' =>
    ⟨d i,h0 i,h1 i,e'⟩

end
end Paper.Occupied
