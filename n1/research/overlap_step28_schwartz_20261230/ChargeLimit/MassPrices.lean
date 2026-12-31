import ChargeLimit.MassLetters

/-! A lower bound for the comparison procedure must allow completely
general mixing, including rows that annihilate all nonzero letters. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}

variable {d x y : ℝ}

lemma price_nonneg (hy : 0 ≤ y) (l : Paper.Field) : 0 ≤ price y l := by
  cases l with
  | bilinear => rw [price]; positivity
  | strength => rw [price]; split <;> positivity

lemma row_nonneg (hy : 0 ≤ y) (Z : MatrixZ) (l : Paper.Field) : 0 ≤ row y Z l :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (price_nonneg hy _)

lemma price_le (hx : 0 ≤ x) (hd : 1 ≤ d) (hy : 0 ≤ y) (h : x ≤ d * y) (l : Paper.Field) :
    price x l ≤ d^2 * price y l := by
  cases l with
  | bilinear =>
    rw [price,price]
    have he := pow_le_pow_left₀ hx h 2
    rw [mul_pow] at he
    nlinarith
  | strength i j α =>
    rw [price,price]
    split
    · simp
    have he := h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide : 2 ≠ 0)) hy)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (by norm_num)

theorem bill_le (hx : 0 ≤ x) (hd : 1 ≤ d) (hy : 0 ≤ y) (h : x ≤ d*y)
    (Z : MatrixZ) (l : Fin k → Paper.Field) :
    bill x Z l ≤ (d^2)^k * bill y Z l := by
  have he : (d^2)^k = ∏ _ : Fin k, d^2 := by simp
  rw [bill,bill,he,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => row_nonneg hx _ _) (fun i _ => ?_)
  rw [row,row,Finset.mul_sum]
  refine Finset.sum_le_sum (fun m _ => ?_)
  rw [mul_left_comm (d^2)]
  exact mul_le_mul_of_nonneg_left (price_le hx hd hy h m) (norm_nonneg _)

end ChargeLimit.MassBound
