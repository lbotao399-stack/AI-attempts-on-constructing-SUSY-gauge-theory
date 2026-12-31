import ChargeLimit.MassReference

/-! Quantitative converse to the reference-window estimate.
All constants depend only on arity and the supplied relative bound. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.MassBound
variable {n : Type} [Fintype n] [DecidableEq n] {N : ℕ+}
open Minor Contact ChargeLimit.Finite MeasureTheory Filter
open scoped Topology SchwartzMap
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
open Pressure

lemma transfer (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c) (hk : 0 < k)
    {b t : ℝ} (hb : 1 ≤ b) (ht : t ≤ 1) (h : (b*(N:ℝ))⁻¹ ≤ t)
    (Z : MatrixZ) (l : Fin k → Paper.Field) :
    ratio N β c (window N b) * bill (N:ℝ) Z l ≤ penalty k * offer N β c Z l t := by
  have hu := in_window N hb
  have hp := hu.1.trans_le h
  have hr := zero_le_one.trans (range_ratio N β hc (allowed hu.1 hu.2)).1
  refine (mul_le_mul_of_nonneg_left (rescale_bill N hk Z l hp) hr).trans ?_
  rw [offer,penalty]
  have he := mul_le_mul_of_nonneg_right (window_gap hN β hc hb ht h)
    (mul_nonneg (show 0 ≤ ((max 1 (coefficient k)⁻¹)^2)^k by positivity)
      (bill_nonneg (inv_pos.mpr hp).le Z l))
  unfold window at he
  convert he using 1 <;> ring

theorem window_necessary (hN : 3 ≤ N.val) (β : ℝ) (hc : IsCutoff c) (hk : 0 < k)
    {Z : MatrixZ} {l : Fin k → Paper.Field} {d : ℝ} (hd : 1 ≤ d)
    (hZ : 0 < bill (N:ℝ) Z l) (h : optimal N β c Z l ≤ d * bill (N:ℝ) Z l) :
    ratio N β c (window N (2*d)) ≤ penalty k * (2*d) := by
  obtain ⟨t,ht,he⟩ := near hd hZ h
  have hd' : 1 ≤ 2*d := by linarith
  have hs := near_scale hk hc hd' ht he
  apply le_of_mul_le_mul_right _ hZ
  rw [mul_assoc]
  exact (transfer hN β hc hk hd' ht.2 hs Z l).trans
    (mul_le_mul_of_nonneg_left he.le (penalty_pos k).le)

end ChargeLimit.MassBound
