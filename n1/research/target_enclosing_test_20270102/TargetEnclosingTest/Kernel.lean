import TargetEnclosingTest.Local
import TargetEnclosingTest.Slots

/-! A local point kernel suffices. The test can cross no spectator slab in its chosen frame, but there is no common frame requirement at two different points. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
open MeasureTheory
def Kernel (Z : Tst →+ ℂ) (L : ℝ) (u : E4) (s : ℝ) : Prop :=
  ∃ K : E4 → ℂ, (∀ v ∈ Metric.closedBall u s, ‖K v‖ ≤ L) ∧
    ∀ f : Tst, tsupport f ⊆ Metric.closedBall u s →
      Integrable (fun v => K v * f v) ∧ Z f = ∫ v, K v * f v

theorem within_of_kernel {Z : Tst →+ ℂ} {L s : ℝ} {u : E4} (h : Kernel Z L u s) :
    Within Z L u s := by
  intro f q
  obtain ⟨K,b,a⟩ := h
  rw [(a f q).2,← integral_const_mul]
  refine norm_integral_le_of_norm_le (f.integrable.norm.const_mul L) ?_
  filter_upwards with v
  rw [norm_mul]
  by_cases e : f v = 0
  · simp [e]
  exact mul_le_mul_of_nonneg_right
    (b v (q (subset_closure (show v ∈ Function.support f from e)))) (norm_nonneg _)

variable (Θ : I4 → I4 → Tst →ₗ[ℂ] ℂ) (R : I4 → Tst →ₗ[ℂ] ℂ) (o : ℂ)

def Panel (x : J → E4) (w L : ℝ) : Prop :=
  ∀ a, AtPoints x w L (entry Θ R o a)

def PointPanel (x : J → E4) (w L : ℝ) : Prop :=
  ∀ a (i : Fin (menu J)) (u : E4), Isolated x i w u →
    ∃ s : ℝ, 0 < s ∧ s ≤ w ∧ Kernel (entry Θ R o a) L u s

theorem reduce {x : J → E4} {w L : ℝ} (h : PointPanel Θ R o x w L) :
    Panel Θ R o x w L := by
  intro a i y e
  obtain ⟨s,p,_,m⟩ := h a i y e
  exact ⟨s,p,within_of_kernel m⟩

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Kernel
#print axioms TargetEnclosingTest.within_of_kernel
#print axioms TargetEnclosingTest.Panel
#print axioms TargetEnclosingTest.PointPanel
#print axioms TargetEnclosingTest.reduce
