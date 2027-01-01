import ChargeLimit.FlatGauge.Axial

/-! Averaging over the cuts controls all previously treated directions at once. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatGauge

open Force (chord action)
open Bulk (count)
variable {N : ℕ+} {V : GaugeField N} {U : GaugeField (N*2)}
  {x : Paper.Lattice N} {i j : Fin 4} {L : ℕ+} {r : ℕ} {a b d δ ε : ℝ}

variable {s : Finset (Fin 4)}

lemma total_planes (s : Finset (Fin 4)) (he : ∀ j, plane V i j ≤ 8*a) (ha : 0 ≤ a) :
    ∑ j ∈ s, plane V i j ≤ 32 * a := by
  have ht : (s.card:ℝ) ≤ 4 := by
    have hc := Finset.card_le_univ s
    rw [Fintype.card_fin] at hc
    exact_mod_cast hc
  have hb := Finset.sum_le_card_nsmul s (plane V i) (8*a) (fun j _ => he j)
  rw [nsmul_eq_mul] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 8*a)).trans_eq (by ring))

lemma other (L : ℕ+) (hi : i ∉ s) (V : GaugeField N) :
    ∑ z : ZMod L.val, amount (sweep (L:=L) V i z) s ≤
      L.val * (2 * amount V s + 2 * (L.val:ℝ)^2 * ∑ j ∈ s, plane V i j) := by
  unfold amount
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j hj => transverse V L (show i ≠ j from fun e => hi (e ▸ hj))

theorem others (L : ℕ+) (hi : i ∉ s) (he : ∀ j, plane V i j ≤ 8*a) (ha : 0 ≤ a) :
    ∑ z : ZMod L.val, amount (sweep (L:=L) V i z) s ≤
      L.val * (2 * amount V s + 64 * (L.val:ℝ)^2 * a) := by
  have ht := total_planes s he ha
  refine (other L hi V).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg _))
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * (L.val:ℝ)^2)).trans_eq (by ring)

end ChargeLimit.FlatGauge
