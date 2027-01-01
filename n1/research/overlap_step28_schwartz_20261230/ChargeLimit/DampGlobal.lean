import ChargeLimit.DampStep
import ChargeLimit.DampClip

/-! A globally defined contraction. The clipping will be removed at an interior solution. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

def advance (s : ℝ) (V X : Field N) := L.update s V (clip (L.radius/2) X)

lemma advance_free (s : ℝ) (V X : Field N) : Free (L.advance s V X) :=
  L.free_step s V (clip_free _ _)

variable {V : Field N}

lemma inside (hv : ‖V‖ ≤ L.radius/2) (X : Field N) :
    ‖V + clip (L.radius/2) X‖ ≤ L.radius := by
  exact (norm_add_le _ _).trans (by linarith [clip_le (half_pos L.pos).le X])

lemma contract (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) (X Y : Field N) :
    sq (L.advance s V X - L.advance s V Y) ≤ L.ratio^2 * sq (X-Y) := by
  exact (L.contraction hs (L.inside hv X) (L.inside hv Y)
    ((clip_free _ _).sub (clip_free _ _))).trans
      (mul_le_mul_of_nonneg_left (clip_short _ _ _) (sq_nonneg _))

lemma powers (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) (X Y : Field N) (n : ℕ) :
    sq ((L.advance s V)^[n] X - (L.advance s V)^[n] Y) ≤ (L.ratio^n)^2 * sq (X-Y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ L.ratio n,mul_pow,
      mul_comm _ (L.ratio^2),mul_assoc]
    exact (L.contract hs hv _ _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

end Bounds

end ChargeLimit.Chart
