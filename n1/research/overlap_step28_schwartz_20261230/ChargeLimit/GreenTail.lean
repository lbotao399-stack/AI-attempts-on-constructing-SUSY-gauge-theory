import ChargeLimit.GreenResponse

/-! Absolute row bounds for the derivative of the stationary section at every small background. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma response_row (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (i : Index N) :
    massRow (L.response hs hx) i ≤ 1+L.K :=
  row_le (add_nonneg zero_le_one L.K_pos.le) (L.response_bound hs hx) i

lemma exterior (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) {i : Index N} {n : ℕ}
    (h : ∀ j, Near (n+1) i j → Y j = 0) :
    |L.response hs hx Y i| ≤ L.gain n * L.K * ‖Y‖ := by
  have h0 (j) (hj : Near n i j) : block c s X Y j = 0 := by
    have he := block_small (Y:=Y) (Z:=0) (L.ready hs hx) (i:=j)
      (fun k hk => h k (hj.add hk))
    simpa only [map_zero,Pi.zero_apply] using he
  rw [response_apply,Pi.sub_apply,h i (Near.refl _ _),zero_sub,abs_neg,K]
  refine (L.outside hs hx h0).trans ?_
  exact (mul_le_mul_of_nonneg_left (L.block_norm hs hx Y)
    (mul_nonneg (L.gain_pos _).le L.total_pos.le)).trans (le_of_eq (by ring))

lemma response_tail (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (i : Index N) (n : ℕ) :
    farRow (L.response hs hx) i (n+1) ≤ L.gain n * L.K :=
  far_le (mul_nonneg (L.gain_pos _).le L.K_pos.le) _ (fun _ he => L.exterior hs hx he)

theorem response_exp :
    ∃ D q : ℝ, 0 < D ∧ 0 < q ∧ q < 1 ∧ ∀ (N : ℕ+) (s : ℝ) (X : Field N)
      (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (i : Index N) (n : ℕ),
      farRow (L.response hs hx) i (n+1) ≤ D * q^n := by
  obtain ⟨D,hD,h⟩ := L.exponential
  refine ⟨D*L.K,L.decay,mul_pos hD L.K_pos,L.decay_pos,L.decay_lt,?_⟩
  intro N s X hs hx i n
  rw [mul_right_comm D L.K]
  exact (L.response_tail hs hx i n).trans (mul_le_mul_of_nonneg_right (h n) L.K_pos.le)

end Bounds

end ChargeLimit.Chart
