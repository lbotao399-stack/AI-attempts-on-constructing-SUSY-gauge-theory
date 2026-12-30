import MixFirst

/-!
# From the three boost directions to all translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem reach_time (U : PoincareRep H) (z : H) {x : E4} (a : x ≠ 0)
    (p : ∀ j, Fixed U z (mix j x)) : Fixed U z (axis 0) := by
  by_cases h : ∃ j : Fin 3, x j.succ ≠ 0
  · obtain ⟨j,r⟩ := h
    obtain ⟨k,kj⟩ := exists_ne j
    have u := next_ray U (p j) k
    rw [cross j k kj.symm] at u
    have v := next_ray U (rescale r u) k
    rwa [mix_space] at v
  push_neg at h
  have m : x 0 ≠ 0 := by
    intro q
    apply a
    ext i
    cases i using Fin.cases
    · exact q
    · exact h _
  have u := p 0
  rw [mix,h,zero_smul,zero_add] at u
  have v := next_ray U (rescale m u) 0
  rwa [mix_space] at v

theorem reach_all (U : PoincareRep H) (z : H) {x : E4} (a : x ≠ 0)
    (p : ∀ j, Fixed U z (mix j x)) (y : E4) : U.trans y z = z := by
  have h := reach_time U z a p
  refine all_trans (fun i => ?_) y
  cases i using Fin.cases with
  | zero => exact h
  | succ j =>
    have q := next_ray U h j
    rwa [mix_time] at q

#print axioms SpacetimeMixing.reach_time
#print axioms SpacetimeMixing.reach_all
end SpacetimeMixing
