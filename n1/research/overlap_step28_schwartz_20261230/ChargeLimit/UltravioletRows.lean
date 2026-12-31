import ChargeLimit.UltravioletGrowth

/-! Explicit necessary growth condition on the bare bilinear rows.
The only extra hypothesis here is the scalar mass window. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}

def magnitude (Z : Matrix Paper.Field Paper.Field ℂ) (u : Bool) :=
  ∑ m, ‖Z (.bilinear u) m‖

lemma row_eq {Z : Matrix Paper.Field Paper.Field ℂ} (hz : Finite.Graded Z)
    (x : ℝ) (u : Bool) :
    MassBound.row x Z (.bilinear u) = magnitude Z u * (6*x^2+6) := by
  rw [MassBound.row,magnitude,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  cases m with
  | bilinear => rfl
  | strength i j α =>
    rw [hz _ _ (by simp [Paper.Field.fermionic]),norm_zero,zero_mul,zero_mul]

lemma bill_upper (hl : L.Scaling) (n : ℕ) :
    MassBound.bill (L.N n:ℝ) (L.Z n) pairLabels ≤
      144 * ((L.N n:ℝ)^4 * magnitude (L.Z n) false * magnitude (L.Z n) true) := by
  rw [MassBound.bill,Fin.prod_univ_two,
    show pairLabels 0 = .bilinear false from rfl,show pairLabels 1 = .bilinear true from rfl,
    row_eq (hl.parity n),row_eq (hl.parity n)]
  have hn := MassBound.period_one (L.N n)
  have h : 6 * (L.N n:ℝ)^2 + 6 ≤ 12 * (L.N n:ℝ)^2 := by nlinarith
  have hp (u) : 0 ≤ magnitude (L.Z n) u :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  rw [mul_mul_mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by positivity) h)
    (mul_nonneg (hp _) (hp _)))
  exact le_of_eq (by ring)

theorem bare_growth (hl : L.Scaling) (hs : Free.LatticeShort L) (hw : MassBound.HasWindow L) :
    Tendsto (fun n => (L.N n:ℝ)^4 * magnitude (L.Z n) false * magnitude (L.Z n) true)
      atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [(row_growth hl hs hw).eventually (eventually_ge_atTop (144*M))]
    with n hn
  exact le_of_mul_le_mul_left (hn.trans (bill_upper hl n)) (by norm_num : (0:ℝ) < 144)

end ChargeLimit.Ultraviolet
