import TargetGenerationWords.Projected

/-! Only the ordered limits are used. Each finite list is tested on common cutoffs at a common period. A frequently good diagonal would be insufficient. -/

namespace TargetGenerationWords
noncomputable section
open Filter Topology
variable {I : Type}
def observed (L : List I) (a : I → ℕ → ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ η > 0, ∃ᶠ m in atTop, ∃ᶠ n in atTop, ∀ i ∈ L, a i m n ≤ B + η

theorem nested {L : List I} {a : I → ℕ → ℕ → ℝ} {t : I → ℕ → ℝ} {v : I → ℝ}
    {B : ℝ} (outer : ∀ i ∈ L, Tendsto (t i) atTop (𝓝 (v i)))
    (inner : ∀ i ∈ L, ∀ᶠ m in atTop, Tendsto (a i m) atTop (𝓝 (t i m))) :
    observed L a B ↔ ∀ i ∈ L, v i ≤ B := by
  constructor
  · intro g i hi
    apply le_of_forall_pos_le_add
    intro η hη
    refine le_of_tendsto_of_frequently (outer i hi) ?_
    exact ((g η hη).and_eventually (inner i hi)).mono fun _ h =>
      le_of_tendsto_of_frequently h.2 (h.1.mono fun _ r => r i hi)
  · intro h η hη
    have good : ∀ᶠ m in atTop, ∀ i ∈ L, ∀ᶠ n in atTop, a i m n ≤ B + η := by
      apply (eventually_all_finite L.finite_toSet).mpr
      intro i hi
      have lim := (outer i hi).eventually (gt_mem_nhds
        ((h i hi).trans_lt (lt_add_of_pos_right _ hη)))
      exact (lim.and (inner i hi)).mono fun _ r => r.2.eventually_le_const r.1
    exact good.frequently.mono fun _ h =>
      ((eventually_all_finite L.finite_toSet).mpr h).frequently

end
end TargetGenerationWords

#print axioms TargetGenerationWords.observed
#print axioms TargetGenerationWords.nested
