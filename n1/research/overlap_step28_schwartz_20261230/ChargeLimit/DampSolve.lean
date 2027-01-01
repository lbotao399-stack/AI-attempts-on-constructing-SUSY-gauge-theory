import ChargeLimit.DampLimit

/-! The fixed point depends Lipschitz continuously on fixed crossing data in maximum norm. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

variable {V W : Field N}

def solve (s : ℝ) (V : Field N) := limit (L.advance s V)
def K := L.total * (count 1 * L.C)
lemma K_pos : 0 < L.K := mul_pos L.total_pos (mul_pos (count_pos _) L.C_pos)

lemma mixes (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) : L.Mixes (L.advance s V) :=
  L.iterations hs hv

lemma fixed (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) :
    L.advance s V (L.solve s V) = L.solve s V := (L.mixes hs hv).fixed

lemma solve_free (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) : Free (L.solve s V) := by
  rw [← L.fixed hs hv]
  exact L.advance_free _ _ _

lemma half : ‖(0:Field N)‖ ≤ L.radius/2 := by rw [norm_zero]; exact (half_pos L.pos).le

lemma grad_zero (hs : |s| ≤ L.radius) : grad c s (0:Field N) = 0 :=
  grad_eq_zero.mpr fun _ _ => L.stationary hs _

lemma solve_zero (hs : |s| ≤ L.radius) : L.solve s (0:Field N) = 0 := by
  apply Eq.symm
  apply (L.mixes hs L.half).unique
  have h0 : Free (0:Field N) := fun _ _ => rfl
  rw [advance,clip_eq h0 L.half,update,add_zero,L.grad_zero hs,smul_zero,sub_zero]

theorem stable (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) (hw : ‖W‖ ≤ L.radius/2) :
    ‖L.solve s V - L.solve s W‖ ≤ L.K * ‖V-W‖ := by
  have h := (L.mixes hs hw).residual (L.solve s V)
  have he := L.boundary hs hv hw (L.solve s V)
  rw [L.fixed hs hv] at he
  rw [K,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left he L.total_pos.le)

theorem small (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) :
    ‖L.solve s V‖ ≤ L.K * ‖V‖ := by
  simpa only [L.solve_zero hs,sub_zero] using L.stable hs hv L.half

end Bounds

end ChargeLimit.Chart
