import WkClaim
import WkExtension
import ProfileMargin

/-!
# Every prescribed real clock has a compact test on a prescribed ball
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace WeakWard
variable {T : Theory}

open LocalStress

theorem slab_plateau {ρ τ r : ℝ} {g : Test} {η : ℝ → ℂ}
    (a : ∀ x, τ < |x 0| → g x = 0)
    (b : ∀ x, spaceSq x ≤ r^2 → g x = η (x 0))
    (c : ∀ t, τ < |t| → η t = 0)
    (m : ρ + τ ≤ r) : Plateau ρ g η := by
  intro x hx
  by_cases h : τ < |x 0|
  · rw [a x h, c _ h]
  apply b
  have e : √(spaceSq x) < r := by linarith [le_of_not_gt h]
  exact (Real.sqrt_le_iff.mp e.le).2

theorem real_clock {ρ τ r : ℝ} (m : ρ + τ ≤ r)
    (η : ℝ → ℝ) (s : ContDiff ℝ ∞ η) (b : tsupport η ⊆ Set.Icc (-τ) τ) :
    ∃ g : Test, HasCompactSupport g ∧ (∀ x, τ < |x 0| → g x = 0) ∧
      (∀ x, spaceSq x ≤ r^2 → g x = (η (x 0) : ℂ)) ∧ Plateau ρ g (fun t => η t) := by
  have u (t : ℝ) (l : τ < |t|) : (η t : ℂ) = 0 := by
    apply ofReal_eq_zero.mpr
    by_contra p
    exact (not_le.mpr l) (abs_le.mpr (b (subset_tsupport _ p)))
  obtain ⟨g,c,z,d⟩ := time_extension (ofRealCLM.contDiff.comp s)
    (isCompact_closedBall (0:E4) (√(τ^2+r^2)))
  have a (x : E4) (h : τ < |x 0|) : g x = 0 := z x (u _ h)
  have e (x : E4) (h : spaceSq x ≤ r^2) : g x = (η (x 0) : ℂ) := by
    by_cases p : τ < |x 0|
    · rw [a _ p, u _ p]
    exact d _ (in_ball (le_of_not_gt p) h)
  exact ⟨g,c,a,e,slab_plateau a e u m⟩

#print axioms WeakWard.slab_plateau
#print axioms WeakWard.real_clock
end WeakWard
