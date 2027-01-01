import TargetEnclosingTest.Compact
import TargetEnclosingTest.Flat

/-! The cutoff takes its plateau value on the open eighth-balls of all the marked centers, including centers repeated within either group. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
def Cross (A : Finset J) (x : J → E4) (r : ℝ) :=
  ∀ i ∈ A, ∀ j ∉ A, r ≤ dist (x i) (x j)

def Near (x : J → E4) (r : ℝ) (y : E4) := ∃ j, dist y (x j) < r/8

variable {A : Finset J} {x : J → E4} {r : ℝ} (p : 0 < r) {y : E4}
include p

omit [Fintype J] in
theorem one_near {j : J} (q : j ∈ A) (b : dist y (x j) < r/8) :
    shape A x r =ᶠ[𝓝 y] fun _ => 1 := by
  filter_upwards [((continuous_id.dist (continuous_const (y := x j))).continuousAt
    (x := y)).eventually (gt_mem_nhds b)] with v h
  exact inner p q (le_of_lt h)

theorem zero_away (h : ∀ i ∈ A, r/4 < dist y (x i)) :
    shape A x r =ᶠ[𝓝 y] fun _ => 0 := by
  have a : ∀ᶠ v in 𝓝 y, ∀ i ∈ A, r/4 ≤ dist v (x i) := by
    refine eventually_all.mpr fun i => ?_
    by_cases b : i ∈ A
    · filter_upwards [((continuous_id.dist (continuous_const (y := x i))).continuousAt
        (x := y)).eventually (lt_mem_nhds (h i b))] with v t _
      exact le_of_lt t
    exact Eventually.of_forall fun _ q => (b q).elim
  exact a.mono (fun _ t => outer p t)

theorem constant_near (s : Cross A x r) (t : Near x r y) :
    ∃ z : ℂ, shape A x r =ᶠ[𝓝 y] fun _ => z := by
  obtain ⟨j,b⟩ := t
  by_cases h : j ∈ A
  · exact ⟨1,one_near p h b⟩
  refine ⟨0,zero_away p fun i q => ?_⟩
  have v := (s i q j h).trans (dist_triangle (x i) y (x j))
  rw [dist_comm (x i) y] at v
  linarith

theorem flat_near (a : I4 → ℂ) {z : ℂ}
    (t : shape A x r =ᶠ[𝓝 y] fun _ => z) :
    Flat (potential A x p a) (fun j => a j * z) y := by
  intro j
  filter_upwards [t] with v b
  rw [potential_apply,b]
  simp [parabola,factor]
  ring

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Cross
#print axioms TargetEnclosingTest.Near
#print axioms TargetEnclosingTest.one_near
#print axioms TargetEnclosingTest.zero_away
#print axioms TargetEnclosingTest.constant_near
#print axioms TargetEnclosingTest.flat_near
