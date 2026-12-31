import ChargeLimit.MassOptimal
import ChargeLimit.MassPrices
import ChargeLimit.MassSlope

/-! Optimizing over all scalar comparison masses leaves at least a
linear price in the period per field vector. This statement concerns
the upper bound, and gives no lower bound on the correlations. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Pressure

theorem obstruction (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c)
    (Z : MatrixZ) (l : Fin k → Paper.Field) :
    bill (coefficient k * (N:ℝ)) Z l ≤ optimal N β c Z l := by
  apply lower
  intro t ht
  rw [offer]
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    rw [bill,bill,Fin.prod_univ_zero,Fin.prod_univ_zero,mul_one]
    exact (range_ratio N β hc (allowed ht.1 ht.2)).1
  obtain ⟨d,hd,he,hf⟩ := slope N hk ht.1
  have hy := (inv_pos.mpr ht.1).le
  have hx := mul_nonneg (coefficient_pos hk).le (show 0 ≤ (N:ℝ) by positivity)
  refine (bill_le hx hd hy he Z l).trans (mul_le_mul_of_nonneg_right ?_ (bill_nonneg hy Z l))
  rw [hf]
  exact ratio_lower hN β hc (allowed ht.1 ht.2)

theorem unmixed (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c)
    (l : Fin k → Paper.Field) :
    ∏ i, price (coefficient k * (N:ℝ)) (l i) ≤ optimal N β c 1 l := by
  simpa only [bill,row_id] using obstruction hN β hc 1 l

end ChargeLimit.MassBound
