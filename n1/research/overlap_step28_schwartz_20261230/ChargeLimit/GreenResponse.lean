import ChargeLimit.GreenUniform

/-! First-order response from the exact implicit equation and the free inverse. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

open Asymptotics

def response (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) : Field N →L[ℝ] Field N :=
  ContinuousLinearMap.id ℝ _ - (L.green hs hx) ∘L block c s X

lemma response_apply (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) :
    L.response hs hx Y = Y - L.green hs hx (block c s X Y) := rfl

lemma response_eq (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) :
    block c s X (L.response hs hx Y) = 0 := by
  rw [response_apply,map_sub,L.right hs hx,(block_free _ _).eq,sub_self]

lemma response_free (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) :
    Free (L.response hs hx Y - Y) := by
  rw [response_apply,sub_right_comm,sub_self]
  exact free_zero.sub (L.green_free hs hx _)

lemma response_bound (hs : |s| ≤ L.radius) (hx : ‖X‖ ≤ L.radius) (Y : Field N) :
    ‖L.response hs hx Y‖ ≤ (1+L.K) * ‖Y‖ := by
  rw [response_apply,add_mul,one_mul,K,mul_assoc]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((L.bound hs hx _).trans
    (mul_le_mul_of_nonneg_left (L.block_norm hs hx Y) L.total_pos.le)))

variable {V W : Field N}
lemma nearby (hv : ‖V‖ < L.margin) : ∀ᶠ W in 𝓝 V, ‖W‖ ≤ L.margin :=
  (continuous_norm.continuousAt.eventually (gt_mem_nhds hv)).mono fun _ h => h.le

lemma increments (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) :
    (fun W => L.actual s W - L.actual s V) =O[𝓝 V] (fun W => W - V) :=
  isBigO_iff.mpr ⟨1+L.K,(L.nearby hv).mono fun _ hw => L.actual_stable hs hw hv.le⟩

lemma continuity (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) : ContinuousAt (L.actual s) V := by
  have hz : Tendsto (fun W => W-V) (𝓝 V) (𝓝 0) := by
    simpa using (show Tendsto (fun W => W) (𝓝 V) (𝓝 V) from tendsto_id).sub_const V
  have h := ((L.increments hs hv).trans_tendsto hz).add_const (L.actual s V)
  simp only [sub_add_cancel,zero_add] at h
  exact h

end Bounds

end ChargeLimit.Chart
