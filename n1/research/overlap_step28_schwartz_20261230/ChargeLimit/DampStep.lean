import ChargeLimit.DampLipschitz

/-! A uniform damped gradient step contracts the free squared distance by an explicit factor. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

lemma identity (X Y : Field N) (t : ℝ) :
    sq (X - t • Y) = sq X - 2*t * inner Y X + t^2 * sq Y := by
  simp only [sq,inner,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma squeeze (h : sq X ≤ 128 * inner Y X) (k : sq Y ≤ L.C^2 * sq X) :
    sq (X - L.step • Y) ≤ L.ratio^2 * sq X := by
  rw [identity,L.ratio_sq]
  have hd := mul_le_mul_of_nonneg_left h L.step_pos.le
  have hu := mul_le_mul_of_nonneg_left k (sq_nonneg L.step)
  rw [← mul_assoc,L.step_sq] at hu
  linarith

def update (L : Bounds c) (s : ℝ) (V X : Field N) :=
  X - L.step • grad c s (V+X)

lemma contraction (hs : |s| ≤ L.radius) {V : Field N}
    (hx : ‖V+X‖ ≤ L.radius) (hy : ‖V+Y‖ ≤ L.radius) (hd : Free (X-Y)) :
    sq (L.update s V X - L.update s V Y) ≤ L.ratio^2 * sq (X-Y) := by
  have he : V+X-(V+Y) = X-Y := by abel
  have h := L.increasing hs hx hy (by rwa [he])
  have k := L.lipschitz hs hx hy
  rw [he] at h k
  rw [update,update,sub_sub_sub_comm,← smul_sub]
  exact L.squeeze h k

lemma free_step (s : ℝ) (V : Field N) (h : Free X) : Free (L.update s V X) := by
  apply h.sub
  intro i hi
  rw [Pi.smul_apply,grad_free _ _ _ i hi,smul_zero]

end Bounds

end ChargeLimit.Chart
