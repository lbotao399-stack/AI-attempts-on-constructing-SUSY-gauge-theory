import ChargeLimit.TransportOrdered

/-! A relative test of cancellation. Its normalization allows unbounded mixing ratios and arbitrary phases. -/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit.Mixing
variable {ι : Type*} {l : Filter ι} {r x y : ι → ℂ} {s t z : ℂ}

def size (r : ℂ) := 1 + ‖r‖
def relative (r x y : ℂ) := (x + r*y) / (size r:ℂ)

lemma one (r : ℂ) : 1 ≤ size r := le_add_of_nonneg_right (norm_nonneg _)
lemma positive (r : ℂ) : 0 < size r := zero_lt_one.trans_le (one r)
lemma nonzero (r : ℂ) : (size r:ℂ) ≠ 0 := by exact_mod_cast (positive r).ne'

lemma norm_size (r : ℂ) : ‖(size r:ℂ)‖ = size r := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (positive _)]

lemma identity (r x y : ℂ) :
    (size r:ℂ) * relative r x y = x + r*y := mul_div_cancel₀ _ (nonzero _)

lemma relative_le (r x y : ℂ) : ‖relative r x y‖ ≤ ‖x + r*y‖ := by
  rw [relative,norm_div,norm_size]
  exact div_le_self (norm_nonneg _) (one r)

lemma solve (r x y : ℂ) (hy : y ≠ 0) :
    r = (size r:ℂ) * (relative r x y / y) - x/y := by
  rw [← mul_div_assoc,identity,← sub_div,add_sub_cancel_left,mul_div_cancel_right₀ _ hy]

lemma local_bound (r x y : ℂ) (hy : y ≠ 0) (he : ‖relative r x y / y‖ ≤ 1/2) :
    size r ≤ 2 * (1 + ‖x/y‖) := by
  have ht := norm_sub_le ((size r:ℂ) * (relative r x y / y)) (x/y)
  rw [← solve r x y hy,norm_mul,norm_size] at ht
  have hw := mul_le_mul_of_nonneg_left he (positive r).le
  unfold size at *
  linarith

end ChargeLimit.Mixing
