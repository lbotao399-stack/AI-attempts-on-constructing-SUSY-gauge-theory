import TargetEnclosingTest.Cut
import TargetEnclosingTest.Quadratic

/-! Produce genuine complex Schwartz tests for the moving group. All products are taken before any functional is applied. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
variable (A : Finset J) (x : J → E4) {r : ℝ} (p : 0 < r)
include p in
theorem compact_shape : HasCompactSupport (shape A x r) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_iUnion (fun j : J => isCompact_closedBall (x j) (r/4)))
  intro y h
  by_contra z
  have a (i : J) : y ∉ Metric.closedBall (x i) (r/4) :=
    fun b => z (Set.mem_iUnion.mpr ⟨i,b⟩)
  exact h (outer p (fun i _ => le_of_not_ge (fun b => a i (Metric.mem_closedBall.mpr b))))

def cutoff : Tst :=
  (compact_shape A x p).toSchwartzMap (shape_smooth A x r)

theorem parabola_smooth (a : ℂ) : ContDiff ℝ ∞ (parabola a) :=
  (factor a).contDiff.comp (contDiff_norm_sq (𝕜 := ℝ))

def potential (a : I4 → ℂ) (j : I4) : Tst :=
  ((compact_shape A x p).mul_left (f := parabola (a j))).toSchwartzMap
    ((parabola_smooth (a j)).mul (shape_smooth A x r))

theorem potential_apply (a : I4 → ℂ) (j : I4) (y : E4) :
    potential A x p a j y = parabola (a j) y * shape A x r y := rfl

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.compact_shape
#print axioms TargetEnclosingTest.cutoff
#print axioms TargetEnclosingTest.parabola_smooth
#print axioms TargetEnclosingTest.potential
#print axioms TargetEnclosingTest.potential_apply
