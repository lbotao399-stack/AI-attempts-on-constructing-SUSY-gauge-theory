import ChargeLimit.ScalarHead

/-! A dimension-independent boundary estimate for products of
nonnegative factors of degree at most two. This is the single-shift induction step. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

structure Balanced (p : ℝ[X]) : Prop where
  pos : Positive p
  balance : ∀ {x : ℝ}, 0 ≤ x → ∀ q : ℕ,
    low p x q * (p.eval x - low p x q) ≤
      ((q:ℝ)+1) * p.eval x * band p x q

lemma balanced_const (ha : 0 ≤ x) : Balanced (C x) := by
  have hp : Positive (C x) := by
    intro j
    rw [coeff_C]
    split <;> first | exact ha | exact le_rfl
  refine ⟨hp,fun {y} hy q => ?_⟩
  have hn : 0 ≤ ((q:ℝ)+1) * eval y (C x) * band (C x) y q :=
    mul_nonneg (mul_nonneg (by positivity) (hp.eval_nonneg hy)) (hp.band_nonneg hy q)
  by_cases h : q = 0
  · rw [h,low_zero,zero_mul]
    exact h ▸ hn
  have he : eval y (C x) = low (C x) y q :=
    eval_eq_sum_range' (by rw [natDegree_C]; omega) y
  exact le_trans (le_of_eq (by rw [he,sub_self,mul_zero])) hn

theorem Balanced.shift (hp : Balanced p) (hx : 0 ≤ x) (hj : j ≤ 2) (q : ℕ) :
    low p x q * (p.eval x - low p x (q-j)) ≤
      ((q:ℝ)+1) * p.eval x * (low p x (q+2-j) - low p x (q-j)) := by
  have hv := hp.pos.eval_nonneg hx
  have hc : 0 ≤ low p x (q+2-j) - low p x (q-j) :=
    sub_nonneg.mpr (hp.pos.low_mono hx (by omega))
  by_cases hz : q ≤ j
  · rw [Nat.sub_eq_zero_of_le hz,low_zero,sub_zero,sub_zero]
    have hi := hp.pos.low_mono hx (show q ≤ q+2-j by omega)
    rw [mul_comm (low _ _ _),mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi hv).trans
      (le_mul_of_one_le_left (mul_nonneg hv (hp.pos.low_nonneg hx _)) (by simp))
  by_cases hj' : j = 0
  · subst j
    exact hp.balance hx _
  have hs : band p x (q-j) = low p x (q+2-j) - low p x (q-j) := by
    rw [band,show q-j+2=q+2-j by omega]
  have h := hp.balance hx (q-j)
  rw [hs] at h
  have hu : low p x q - low p x (q-j) ≤ low p x (q+2-j) - low p x (q-j) :=
    sub_le_sub (hp.pos.low_mono hx (show q ≤ q+2-j by omega)) le_rfl
  have hb := mul_le_mul hu (sub_le_self (p.eval x) (hp.pos.low_nonneg hx _))
    (sub_nonneg.mpr (hp.pos.low_le hx (q-j))) hc
  have hq : ((q-j:ℕ):ℝ)+2 ≤ (q:ℝ)+1 := by
    exact_mod_cast (show q-j+2 ≤ q+1 by omega)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hv) hc
  linarith only [h,hb,hh]

end ChargeLimit.ScalarMass
