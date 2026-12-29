import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Same-argument transport of signed readings

The two positive densities need not factor over the labels seen by a reading.
The harmonic overlap splits off a change of the *whole* signed map. The
second moment uses each map only under its own reference distribution.
-/

noncomputable section
namespace XuGap.Sprint19

open Real MeasureTheory

def jeff (p q : ℝ) : ℝ := (p - q) * (log p - log q)

def overlap (p q : ℝ) : ℝ := 2 * p * q / (p + q)

theorem jeff_ordered {p q : ℝ} (hq : 0 < q) (h : q ≤ p) :
    2 * (p - q) ^ 2 ≤ (p + q) * jeff p q := by
  have hp := hq.trans_le h
  have e := Real.le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr h) hq.le)
  rw [show 1 + (p - q) / q = p / q by field_simp, Real.log_div hp.ne' hq.ne',
    show (p - q) / q + 2 = (p + q) / q by field_simp; ring] at e
  have he := (div_le_iff₀ (div_pos (add_pos hp hq) hq)).mp e
  have hf : 2 * (p - q) ≤ (log p - log q) * (p + q) := by
    field_simp at he
    exact (div_le_div_iff_of_pos_right hq).mp he
  unfold jeff
  linarith only [mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h)]

theorem jeff_control {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    2 * (p - q) ^ 2 ≤ (p + q) * jeff p q := by
  rcases le_total q p with h | h
  · exact jeff_ordered hq h
  · have e := jeff_ordered hp h
    unfold jeff at *
    linarith only [e]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem harmonic_split {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (f g : E) :
    ‖p • f - q • g‖ ≤ |p - q| / (p + q) * (p * ‖f‖ + q * ‖g‖) +
      overlap p q * ‖f - g‖ := by
  have hs := add_pos hp hq
  have h : (p + q) • (p • f - q • g) =
      (p - q) • (p • f + q • g) + (2 * p * q) • (f - g) := by
    rw [smul_sub, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
      show (p + q) * p = (p - q) * p + 2 * p * q by ring,
      show (p + q) * q = 2 * p * q - (p - q) * q by ring, add_smul, sub_smul]
    abel
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = ‖(p + q) • (p • f - q • g)‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    _ ≤ _ := h ▸ norm_add_le _ _
    _ ≤ |p - q| * (p * ‖f‖ + q * ‖g‖) + 2 * p * q * ‖f - g‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      simpa only [norm_smul, Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hq.le] using
        norm_add_le (p • f) (q • g)
    _ = _ := by unfold overlap; field_simp

theorem pointwise_price {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 ≤ t) (f g : E) :
    2 * t * (‖p • f - q • g‖ - overlap p q * ‖f - g‖) ≤
      jeff p q / 2 + t ^ 2 * (p * ‖f‖ ^ 2 + q * ‖g‖ ^ 2) := by
  refine (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (harmonic_split hp hq f g))
    (by positivity : 0 ≤ 2 * t)).trans ?_
  have hvar : (p * ‖f‖ + q * ‖g‖) ^ 2 ≤ (p + q) * (p * ‖f‖ ^ 2 + q * ‖g‖ ^ 2) := by
    linarith only [mul_nonneg (mul_pos hp hq).le (sq_nonneg (‖f‖ - ‖g‖))]
  have h := sq_nonneg (|p - q| - t * (p * ‖f‖ + q * ‖g‖))
  rw [sub_sq, sq_abs] at h
  have hs := add_pos hp hq
  apply le_of_mul_le_mul_left _ hs
  rw [mul_left_comm (p + q) (2 * t), ← mul_assoc (p + q),
    mul_div_cancel₀ _ hs.ne']
  linarith only [h, jeff_control hp hq, mul_le_mul_of_nonneg_left hvar (sq_nonneg t)]

theorem optimize_price {x a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 ≤ t → 2 * t * x ≤ a + t ^ 2 * b) :
    x ≤ √(a * b) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (sqrt_nonneg _)
  rcases hb.eq_or_lt with h0 | hp
  · subst b
    have e := h ((|a| + 1) / x) (by positivity)
    rw [mul_zero, add_zero, mul_assoc, div_mul_cancel₀ _ hx.ne'] at e
    linarith [le_abs_self a, abs_nonneg a]
  apply Real.le_sqrt_of_sq_le
  have e := h (x / b) (by positivity)
  have m := mul_le_mul_of_nonneg_right e hp.le
  rw [mul_assoc (2 * (x / b)), mul_comm x b, ← mul_assoc, mul_assoc 2, div_mul_cancel₀ _ hp.ne',
    add_mul, mul_assoc ((x / b)^2), ← sq, ← mul_pow, div_mul_cancel₀ _ hp.ne'] at m
  linarith only [m]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Neither reading has to be positive, continuous, or normalized.
Both are evaluated on exactly the same argument in the overlap term. -/
theorem signed_price {p q : Ω → ℝ} {f g : Ω → E}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hf : Integrable (fun x => p x • f x) μ)
    (hg : Integrable (fun x => q x • g x) μ)
    (hr : Integrable (fun x => overlap (p x) (q x) * ‖f x - g x‖) μ)
    (hm : Integrable (fun x => p x * ‖f x‖ ^ 2 + q x * ‖g x‖ ^ 2) μ)
    (hj : Integrable (fun x => jeff (p x) (q x)) μ)
    {price : ℝ} (hprice : (∫ x, jeff (p x) (q x) ∂μ) ≤ price) :
    ‖(∫ x, p x • f x ∂μ) - ∫ x, q x • g x ∂μ‖ ≤
      √(price / 2 * ∫ x, p x * ‖f x‖ ^ 2 + q x * ‖g x‖ ^ 2 ∂μ) +
      ∫ x, overlap (p x) (q x) * ‖f x - g x‖ ∂μ := by
  rw [← integral_sub hf hg]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply sub_le_iff_le_add.mp
  apply optimize_price (integral_nonneg (fun x => add_nonneg
    (mul_nonneg (hp x).le (sq_nonneg _)) (mul_nonneg (hq x).le (sq_nonneg _))))
  intro t ht
  have e := integral_mono (((hf.sub hg).norm.sub hr).const_mul (2 * t))
    ((hj.div_const 2).add (hm.const_mul (t ^ 2)))
    (fun x => pointwise_price (hp x) (hq x) ht (f x) (g x))
  simp only [Pi.sub_apply, Pi.add_apply] at e
  have hi : Integrable (fun x => ‖p x • f x - q x • g x‖) μ := (hf.sub hg).norm
  rw [integral_const_mul, integral_sub hi hr,
    integral_add (hj.div_const 2) (hm.const_mul (t ^ 2)),
    integral_div, integral_const_mul] at e
  exact e.trans (add_le_add_right (div_le_div_of_nonneg_right hprice (by norm_num)) _)

end XuGap.Sprint19

#print axioms XuGap.Sprint19.jeff_ordered
#print axioms XuGap.Sprint19.jeff_control
#print axioms XuGap.Sprint19.harmonic_split
#print axioms XuGap.Sprint19.pointwise_price
#print axioms XuGap.Sprint19.optimize_price
#print axioms XuGap.Sprint19.signed_price
