import ChargeLimit.DampWindow
import ChargeLimit.DampPropagation

/-! Dimension-free sup norm estimates for the nonlinear iterates and gradient. -/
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

def gain (n : ℕ) := count n * L.ratio^n

lemma gain_pos (n : ℕ) : 0 < L.gain n := mul_pos (count_pos _) (pow_pos L.ratio_pos _)

theorem iterations (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) (n : ℕ) (X Y : Field N) :
    ‖(L.advance s V)^[n] X - (L.advance s V)^[n] Y‖ ≤ L.gain n * ‖X-Y‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (L.gain_pos n).le (norm_nonneg _))).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact localized (f:=(L.advance s V)^[n]) (pow_nonneg L.ratio_pos.le n) i n X Y
    (L.powers hs hv _ _ n)
    (L.propagate hs hv hv n (fun _ _ => rfl) (fun _ hj => splice_eq hj X Y))

theorem uniform_gradient (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (hy : ‖Y‖ ≤ L.radius) :
    ‖grad c s X - grad c s Y‖ ≤ count 1 * L.C * ‖X-Y‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (count_pos _).le L.C_pos.le) (norm_nonneg _))).mpr fun i => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact localized (f:=grad c s) L.C_pos.le i 1 X Y (L.lipschitz hs (splice_le i 1 hx hy) hy)
    (local_gradient (L.ready hs (splice_le i 1 hx hy)) (L.ready hs hx)
      (fun _ h => splice_eq h X Y))

lemma boundary (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) (hw : ‖W‖ ≤ L.radius/2)
    (X : Field N) :
    ‖L.advance s V X - L.advance s W X‖ ≤ count 1 * L.C * ‖V-W‖ := by
  rw [advance,advance,update,update,norm_sub_rev,sub_sub_sub_cancel_left,← smul_sub,
    norm_smul,Real.norm_of_nonneg L.step_pos.le]
  have h := L.uniform_gradient hs (L.inside hv X) (L.inside hw X)
  rw [add_sub_add_right_eq_sub] at h
  exact (mul_le_of_le_one_left (norm_nonneg _) L.step_le).trans h

end Bounds

end ChargeLimit.Chart
