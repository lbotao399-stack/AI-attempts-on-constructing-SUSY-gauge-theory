import TargetFree.Hankel
import TargetFree.Zoom

/-! A single choice of three plus three smooth profiles works for all entries. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

abbrev Tests := GroupIndex → Test

def freeSheet (σ : ℂ) (F G : Tests) : Matrix Panel Panel ℂ :=
  panel (fun i j => smear σ (F i) (G j))

theorem six_smoothed {σ : ℂ} (hs : σ ≠ 0) {r : ℕ → ℝ} {F G : ℕ → Tests}
    (hr : Tendsto r atTop (𝓝 0))
    (hf : ∀ n i, ProfileAt (r n) (front i) (F n i))
    (hg : ∀ n j, ProfileAt (r n) (back j) (G n j)) :
    ∀ᶠ n in atTop, (∀ i j, Separated (F n i) (G n j)) ∧ IsUnit (freeSheet σ (F n) (G n)) := by
  refine Filter.Eventually.and ?_ ?_
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (smoothed hs (ordered_times i j) hr (fun n => hf n i) (fun n => hg n j)).mono
      fun _ h => h.1
  · refine eventually_unit (A := fun n => freeSheet σ (F n) (G n)) (pointMatrix_unit hs) ?_
    rintro ⟨i,a⟩ ⟨j,b⟩
    exact average_limit (ordered_times i j) hr (fun n => hf n i) (fun n => hg n j)
      (kernel_cont σ a b)

theorem six_tests {σ : ℂ} (hs : σ ≠ 0) {d : ℝ} (hd : 0 < d) :
    ∃ F G : Tests, (∀ i, ProfileAt d (front i) (F i)) ∧
      (∀ j, ProfileAt d (back j) (G j)) ∧
      (∀ i j, Separated (F i) (G j)) ∧ IsUnit (freeSheet σ F G) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h : ∀ n, 0 < r n := fun n => by unfold r; positivity
  choose F hf using fun n i => profile_exists (front i) (h n)
  choose G hg using fun n j => profile_exists (back j) (h n)
  obtain ⟨n,e,c⟩ := ((six_smoothed hs hr hf hg).and (hr.eventually (ge_mem_nhds hd))).exists
  exact ⟨F n,G n,
    fun i => ⟨(hf n i).1.trans (Metric.closedBall_subset_closedBall c),(hf n i).2⟩,
    fun j => ⟨(hg n j).1.trans (Metric.closedBall_subset_closedBall c),(hg n j).2⟩,e⟩

def smaller (F : Tests) (hf : ∀ i, HasCompactSupport (F i)) (z : Space) {a : ℝ}
    (ha : 0 < a) : Tests :=
  fun i => zoom z ha (F i) (hf i)

theorem smaller_separated {F G : Tests}
    (hf : ∀ i, HasCompactSupport (F i)) (hg : ∀ j, HasCompactSupport (G j))
    (sep : ∀ i j, Separated (F i) (G j)) (z : Space) {a : ℝ} (ha : 0 < a) (i j) :
    Separated (smaller F hf z ha i) (smaller G hg z ha j) :=
  zoom_separated z ha (sep i j)

end
end TargetFree

#print axioms TargetFree.Tests
#print axioms TargetFree.freeSheet
#print axioms TargetFree.six_smoothed
#print axioms TargetFree.six_tests
#print axioms TargetFree.smaller
#print axioms TargetFree.smaller_separated
