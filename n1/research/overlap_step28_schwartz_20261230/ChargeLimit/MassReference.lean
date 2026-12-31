import ChargeLimit.MassExpand
import ChargeLimit.MassTransfer

/-! A positive bill and a uniform bound force a near minimizer into
the range in which the reference mass can be used. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Pressure
variable {Z : MatrixZ} {l : Fin k → Paper.Field} {d t : ℝ}

lemma near (hd : 1 ≤ d) (hZ : 0 < bill (N:ℝ) Z l)
    (h : optimal N β c Z l ≤ d * bill (N:ℝ) Z l) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, offer N β c Z l t < (2*d) * bill (N:ℝ) Z l := by
  by_contra! he
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (show d < 2*d by linarith) hZ))
    ((lower he).trans h)

lemma near_scale (hk : 0 < k) (hc : IsCutoff c) (hd : 1 ≤ d) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (h : offer N β c Z l t < d * bill (N:ℝ) Z l) : (d * (N:ℝ))⁻¹ ≤ t := by
  by_contra! he
  have hy := (inv_pos.mpr ht.1).le
  have hs : d * (N:ℝ) ≤ t⁻¹ := by simpa only [inv_inv] using inv_anti₀ ht.1 he.le
  refine (not_le_of_gt h) ?_
  calc
    _ ≤ d^k * bill (N:ℝ) Z l := mul_le_mul_of_nonneg_right (le_self_pow₀ hd hk.ne')
      (bill_nonneg (by positivity) Z l)
    _ ≤ bill t⁻¹ Z l := bill_expand hd (period_one N) hs Z l
    _ ≤ _ := le_mul_of_one_le_left (bill_nonneg hy Z l) (range_ratio N β hc (allowed ht.1 ht.2)).1

end ChargeLimit.MassBound
