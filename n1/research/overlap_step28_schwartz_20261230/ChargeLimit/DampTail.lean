import ChargeLimit.DampInterior

/-! Nonlinear spatial locality. Any perturbation beyond the radius-n cube has exponentially small effect at its center. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

variable {V W : Field N} {i : Index N} {n : ℕ}

theorem tail (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.margin) (hw : ‖W‖ ≤ L.margin)
    (he : ∀ j, Near n i j → V j = W j) :
    |L.actual s V i - L.actual s W i| ≤ L.gain n * L.K * ‖V-W‖ := by
  have hv' := L.room hv
  have hw' := L.room hw
  have ha := L.propagate (X:=L.solve s W) (Y:=L.solve s W) hs hv' hw' n he (fun _ _ => rfl)
  rw [Function.iterate_fixed (L.fixed hs hw') n] at ha
  have hb := L.iterations hs hv' n (L.solve s V) (L.solve s W)
  rw [Function.iterate_fixed (L.fixed hs hv') n] at hb
  have hc := (norm_le_pi_norm _ i).trans hb
  rw [Pi.sub_apply,Real.norm_eq_abs,ha] at hc
  rw [actual,actual,Pi.add_apply,Pi.add_apply,he i (Near.refl n i),
    add_sub_add_left_eq_sub,mul_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_left (L.stable hs hv' hw') (L.gain_pos _).le)

theorem spatial :
    ∃ D q : ℝ, 0 < D ∧ 0 < q ∧ q < 1 ∧ ∀ (N : ℕ+) (s : ℝ) (V W : Field N),
      |s| ≤ L.radius → ‖V‖ ≤ L.margin → ‖W‖ ≤ L.margin →
      ∀ (n : ℕ) (i : Index N), (∀ j, Near n i j → V j = W j) →
        |L.actual s V i - L.actual s W i| ≤ D * q^n * ‖V-W‖ := by
  obtain ⟨D,hD,h⟩ := L.exponential
  refine ⟨D * L.K,L.decay,mul_pos hD L.K_pos,L.decay_pos,L.decay_lt,?_⟩
  intro N s V W hs hv hw n i he
  apply (L.tail hs hv hw he).trans
  rw [mul_right_comm D L.K]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h n) L.K_pos.le) (norm_nonneg _)

end Bounds

end ChargeLimit.Chart
