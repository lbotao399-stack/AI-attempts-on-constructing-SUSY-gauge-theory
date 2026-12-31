import ChargeLimit.MassPrices

/-! On prices at least one, scaling the price scales every insertion
by at least the same factor. The constant subtraction is included. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite Ordered MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
variable {b x y : ℝ}

lemma price_expand (hb : 1 ≤ b) (hx : 1 ≤ x) (he : b*x ≤ y) (m : Paper.Field) :
    b * price x m ≤ price y m := by
  have hp := mul_nonneg (zero_le_one.trans hb) (zero_le_one.trans hx)
  have h := price_le hp (d:=1) le_rfl (hp.trans he) (by rwa [one_mul]) m
  rw [one_pow,one_mul] at h
  refine le_trans ?_ h
  cases m with
  | strength =>
    rw [price,price]
    split <;> ring_nf <;> exact le_rfl
  | bilinear =>
    rw [price,price]
    have hg := mul_nonneg (sub_nonneg.mpr hb)
      (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hb (one_le_pow₀ hx (n:=2))))
    linarith

theorem bill_expand (hb : 1 ≤ b) (hx : 1 ≤ x) (he : b*x ≤ y)
    (Z : MatrixZ) (l : Fin k → Paper.Field) :
    b^k * bill x Z l ≤ bill y Z l := by
  have e : b^k = ∏ _ : Fin k, b := by simp
  rw [bill,bill,e,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => mul_nonneg (zero_le_one.trans hb)
    (row_nonneg (zero_le_one.trans hx) _ _))
  intro i _
  rw [row,row,Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (price_expand hb hx he m) (norm_nonneg _)

end ChargeLimit.MassBound
