import ChargeLimit.ChartUniform

/-! Coordinatewise interval projection followed by deletion of reserved edges is nonexpansive and local. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

def trim (r a : ℝ) := max (-r) (min r a)

lemma trim_le (hr : 0 ≤ r) (a : ℝ) : |trim r a| ≤ r := by
  rw [trim,abs_le]
  exact ⟨le_max_left _ _,max_le (neg_le_self hr) (min_le_left _ _)⟩

lemma trim_eq {a : ℝ} (ha : |a| ≤ r) : trim r a = a := by
  rw [trim,min_eq_right (abs_le.mp ha).2,max_eq_right (abs_le.mp ha).1]

lemma short (r a b : ℝ) : |trim r a - trim r b| ≤ |a-b| := by
  unfold trim
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

def clip (r : ℝ) (X : Field N) := mask N (fun i => trim r (X i))

lemma clip_free (r : ℝ) (X : Field N) : Free (clip r X) := masked _

lemma clip_apply (r : ℝ) (X : Field N) (i : Index N) :
    clip r X i = if i.1 ∈ range (TreeHaar.reserved N) then 0 else trim r (X i) := rfl

lemma clip_le (hr : 0 ≤ r) (X : Field N) : ‖clip r X‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  rw [clip_apply]
  split
  · rwa [norm_zero]
  rw [Real.norm_eq_abs]
  exact trim_le hr _

lemma clip_eq {X : Field N} (h : Free X) (hx : ‖X‖ ≤ r) : clip r X = X := by
  have he : (fun i => trim r (X i)) = X := funext fun i => trim_eq
    (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm X i).trans hx)
  rw [clip,he,h.eq]

lemma clip_short (r : ℝ) (X Y : Field N) : sq (clip r X - clip r Y) ≤ sq (X-Y) := by
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply,Pi.sub_apply,clip_apply,clip_apply]
  split
  · simp [sq_nonneg]
  exact sq_le_sq.mpr (short _ _ _)

end ChargeLimit.Chart
