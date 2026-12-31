import ChargeLimit.TransportNear
import ChargeLimit.TransportPrice

/-! Invert only the five-dimensional reading map. No inverse on the full array space is assumed. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}

open Classical in
def back (M : Slow) : Slow :=
  if h : Function.Injective M then (LinearEquiv.ofInjectiveEndo M h).symm.toLinearMap else 0

variable {M : Slow}

lemma Near.undo (h : Near C L H M) (hL : Ratio C L) (x : Read) : back M (M x) = x := by
  rw [back,dif_pos (h.injective hL)]
  exact (LinearEquiv.ofInjectiveEndo M (h.injective hL)).symm_apply_apply x

lemma Near.redo (h : Near C L H M) (hL : Ratio C L) (x : Read) : M (back M x) = x := by
  rw [back,dif_pos (h.injective hL)]
  exact (LinearEquiv.ofInjectiveEndo M (h.injective hL)).apply_symm_apply x

theorem Near.inverse (h : Near C L H M) (hL : Ratio C L) (x : Read) :
    ‖back M x‖ ≤ 4 * Real.sqrt L * ‖x‖ := by
  simpa only [h.redo hL] using h.lower hL (back M x)

theorem Near.coarse (h : Near C L H M) (hL : Ratio C L) (x : Read) :
    ‖back M x‖ ≤ L ^ ((1/2:ℝ) + 1/1000) * ‖x‖ :=
  (h.inverse hL x).trans (mul_le_mul_of_nonneg_right hL.inverse_cost (norm_nonneg _))

end ChargeLimit.Transport
