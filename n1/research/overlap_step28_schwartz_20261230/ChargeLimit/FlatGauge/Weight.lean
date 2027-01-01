import ChargeLimit.FlatGauge.Trail

/-! Use a weighted square estimate at every step to avoid exponential losses along a line. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

lemma split_sq (hd : 0 < d) (ha : 0 ≤ a) (he : a ≤ b + ε) :
    a^2 / (d+1) ≤ b^2/d + ε^2 := by
  rw [div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ ha he 2).trans ?_
  field_simp
  nlinarith only [sq_nonneg (b-d*ε)]

lemma advance_step (V : GaugeField N) (i j : Fin 4) (r : ℕ) (hd : 0 < d) :
    line (along V i (r+1)) j / (d+1) ≤ line (along V i r) j / d + plane V i j := by
  unfold line plane
  conv_lhs =>
    lhs
    rw [← Equiv.sum_comp (Equiv.addRight (unitStep (N:=N) i))]
  simp only [Finset.sum_div,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => split_sq hd (Force.chord_nonneg _) (triangle V i j r x)

theorem advance (V : GaugeField N) (i j : Fin 4) (r : ℕ) (hd : 0 < d) :
    line (along V i r) j / (d+r) ≤ line V j / d + r*plane V i j := by
  induction r with
  | zero => simp [origin]
  | succ r ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact (advance_step V i j r (show 0 < d + r by positivity)).trans
      ((add_le_add_left ih _).trans_eq (by ring))

end ChargeLimit.FlatGauge
