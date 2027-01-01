import ChargeLimit.DampPowers

/-! Polynomial volume growth times geometric contraction is summable and admits a uniform exponential envelope. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma summable (hr : 0 ≤ r) (ht : r < 1) :
    Summable fun n : ℕ => count n * r^n := by
  have h : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr]
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 2 h).mul_left 48
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left 48
  have h0 := (summable_geometric_of_lt_one hr ht).mul_left 12
  exact ((h2.add h1).add h0).congr fun n => by simp only [count]; ring

theorem series : Summable L.gain := summable L.ratio_pos.le L.ratio_lt

def total := ∑' n, L.gain n

lemma total_pos : 0 < L.total :=
  lt_of_lt_of_le (L.gain_pos 0) (L.series.le_tsum 0 (fun n _ => (L.gain_pos n).le))

def decay := (1+L.ratio)/2
lemma decay_pos : 0 < L.decay := by unfold decay; linarith [L.ratio_pos]
lemma decay_lt : L.decay < 1 := by unfold decay; linarith [L.ratio_lt]

theorem exponential : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, L.gain n ≤ D * L.decay^n := by
  have hd := L.decay_pos
  have he : 0 < L.ratio / L.decay := div_pos L.ratio_pos hd
  have ht : L.ratio / L.decay < 1 := (div_lt_one hd).mpr (by unfold decay; linarith [L.ratio_lt])
  have hs := summable he.le ht
  have h (n : ℕ) := hs.le_tsum n (fun k _ => mul_nonneg (count_pos k).le (pow_nonneg he.le _))
  refine ⟨_,lt_of_lt_of_le (mul_pos (count_pos 0) (pow_pos he 0)) (h 0),fun n => ?_⟩
  rw [← div_le_iff₀ (pow_pos hd n),gain,mul_div_assoc,← div_pow]
  exact h n

end Bounds

end ChargeLimit.Chart
