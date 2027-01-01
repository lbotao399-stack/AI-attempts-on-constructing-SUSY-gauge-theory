import ChargeLimit.CurvatureFactor

/-! The susceptibility of an oriented fourth root controls every single
inverse squared singular value. No choice of eigenvalue multiplicities is made. -/
noncomputable section
open Polynomial
namespace ChargeLimit.Curvature
open ScalarMass (quad quad_eval)
variable {p q g h : ℝ[X]} {x y z : ℝ}

variable {ι : Type} {f : ι → ℝ}

lemma regular_prod (s : Finset ι) (hf : ∀ i, 0 < f i) (hl : ∀ i, f i ≤ 1) :
    Safe (∏ i ∈ s, quad (f i)) ∧ (∏ i ∈ s, quad (f i)).coeff 0 ≠ 0 ∧
    rate (∏ i ∈ s, quad (f i)) = ∑ i ∈ s, excess (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unit,rate,slope,coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,constant,quad_constant,
      add (by rw [quad_constant]; exact (hf i).ne') ih.2.1,rate_quad (hf i).ne']
    exact ⟨attach (hf i) (hl i) ih.1,mul_ne_zero (hf i).ne' ih.2.1,by rw [ih.2.2]⟩

theorem roots [Fintype ι] (hf : ∀ i, 0 ≤ f i) (hl : ∀ i, f i ≤ 1)
    (hp : p.coeff 0 ≠ 0) (h : p^4 = ∏ i, quad (f i)) :
    0 ≤ rate p ∧ 4 * rate p = ∑ i, excess (f i) ∧
      ∀ i, 0 < f i ∧ 1 ≤ (1 + rate p) * f i := by
  have he : (p.coeff 0)^4 = ∏ i, f i := by
    rw [coeff_zero_eq_eval_zero,← eval_pow,h,eval_prod]
    simp only [quad_eval,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  have hn : ∀ i, 0 < f i := fun i => lt_of_le_of_ne (hf i)
    (Finset.prod_ne_zero_iff.mp (he.symm ▸ pow_ne_zero 4 hp : ∏ i, f i ≠ 0)
      i (Finset.mem_univ _)).symm
  obtain ⟨hs,_,hr⟩ := regular_prod Finset.univ hn hl
  rw [← h] at hs hr
  have hd : p ∣ p^4 := dvd_pow_self _ (by decide)
  have hz := hs p hd hp
  rw [power _ hp,Nat.cast_ofNat] at hr
  refine ⟨hz,hr,fun i => ⟨hn i,?_⟩⟩
  rcases (hl i).eq_or_lt with e|ht
  · rw [e,mul_one]
    exact le_add_of_nonneg_right hz
  have hdv := (prime (hn i) ht).dvd_of_dvd_pow (show quad (f i) ∣ p^4 by
    rw [h]
    exact Finset.dvd_prod_of_mem (fun i => quad (f i)) (Finset.mem_univ _))
  obtain ⟨q,hq⟩ := hdv
  have hnq : q.coeff 0 ≠ 0 := by
    rw [hq,constant,mul_ne_zero_iff] at hp
    exact hp.2
  have hh := hs q (dvd_trans (by rw [hq]; exact dvd_mul_left _ _) hd) hnq
  have hm : excess (f i) ≤ rate p := by
    rw [hq,add (by rw [quad_constant]; exact (hn i).ne') hnq,rate_quad (hn i).ne']
    exact le_add_of_nonneg_right hh
  linarith only [(div_le_iff₀ (hn i)).mp hm]

end ChargeLimit.Curvature
