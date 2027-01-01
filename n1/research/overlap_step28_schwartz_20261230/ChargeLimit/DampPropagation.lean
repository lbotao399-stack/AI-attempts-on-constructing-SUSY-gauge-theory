import ChargeLimit.DampGlobal
import ChargeLimit.DampSupport

/-! Finite propagation for iterates, allowing simultaneous variations of boundary data and starting points. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

variable {V W : Field N} {i : Index N}

lemma clip_local (r : ℝ) (he : X i = Y i) : clip r X i = clip r Y i := by
  rw [clip_apply,clip_apply,he]

lemma local_step (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) (hw : ‖W‖ ≤ L.radius/2)
    (he : ∀ j, Near 1 i j → V j = W j) (h : ∀ j, Near 1 i j → X j = Y j) :
    L.advance s V X i = L.advance s W Y i := by
  have hg := local_gradient (i:=i) (L.ready hs (L.inside hv X)) (L.ready hs (L.inside hw Y))
    (fun j hj => by rw [Pi.add_apply,Pi.add_apply,he j hj,clip_local _ (h j hj)])
  rw [advance,advance,update,update,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,hg,
    clip_local _ (h i (Near.refl _ _))]

lemma propagate (hs : |s| ≤ L.radius) (hv : ‖V‖ ≤ L.radius/2) (hw : ‖W‖ ≤ L.radius/2)
    (n : ℕ) (he : ∀ j, Near n i j → V j = W j) (h : ∀ j, Near n i j → X j = Y j) :
    (L.advance s V)^[n] X i = (L.advance s W)^[n] Y i := by
  induction n generalizing i with
  | zero => exact h i (Near.refl _ _)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply L.local_step hs hv hw (fun j hj => he j (hj.mono (by omega)))
    intro j hj
    apply ih
    · exact fun k hk => he k ((hj.add hk).mono (by omega))
    exact fun k hk => h k ((hj.add hk).mono (by omega))

end Bounds

end ChargeLimit.Chart
