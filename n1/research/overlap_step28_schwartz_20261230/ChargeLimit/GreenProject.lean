import ChargeLimit.DampClip

/-! Basic norm and support estimates for the coordinate projection. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {X Y : Field N} {i : Index N}

lemma free_zero : Free (0:Field N) := fun _ _ => rfl

lemma Free.add (h : Free X) (k : Free Y) : Free (X+Y) :=
  fun i hi => by rw [Pi.add_apply,h i hi,k i hi,zero_add]

lemma Free.smul (t : ℝ) (h : Free X) : Free (t • X) :=
  fun i hi => by rw [Pi.smul_apply,h i hi,smul_zero]

lemma mask_local (he : X i = Y i) : mask N X i = mask N Y i := by
  rw [mask_apply,mask_apply,he]

lemma mask_le (X : Field N) : ‖mask N X‖ ≤ ‖X‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  rw [mask_apply]
  split
  · rw [norm_zero]; exact norm_nonneg _
  exact norm_le_pi_norm _ _

lemma mask_sq (X : Field N) : sq (mask N X) ≤ sq X := by
  apply Finset.sum_le_sum
  intro i _
  rw [mask_apply]
  split
  · rw [zero_pow (by decide)]; exact sq_nonneg _
  exact le_rfl

lemma mask_again (X : Field N) : mask N (mask N X) = mask N X := (masked X).eq

end ChargeLimit.Chart
