import TargetEnclosingTest.Menu

/-! Smooth tests for strict time isolation in one of the spin frames. The smaller scale is reserved for perturbing both ends. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
def timeBump {w : ℝ} (p : 0 < w) : ContDiffBump (0:ℝ) :=
  ⟨3*w,4*w,by positivity,by linarith⟩

def clock {k : ℕ} (i : Fin k) (v : E4) : ℝ := frame i v 0

def screen (x : J → E4) {w : ℝ} (p : 0 < w) (i : Fin (menu J)) (y : E4) : ℝ :=
  ∏ j, (1 - timeBump p (clock i (y - x j)))

variable {x : J → E4} {w : ℝ} (p : 0 < w) (i : Fin (menu J))

theorem screen_smooth : ContDiff ℝ ∞ (screen x p i) := by
  unfold screen
  apply contDiff_prod
  intro j _
  apply contDiff_const.sub
  exact (timeBump p).contDiff.comp <| (contDiff_piLp_apply 2).comp <|
    (frame i).contDiff.comp <| contDiff_id.sub contDiff_const

theorem screen_unit (y : E4) : 0 ≤ screen x p i y ∧ screen x p i y ≤ 1 := by
  have h (j : J) : 0 ≤ 1 - timeBump p (clock i (y - x j)) := sub_nonneg.mpr (timeBump p).le_one
  unfold screen
  exact ⟨Finset.prod_nonneg (fun j _ => h j), Finset.prod_le_one (fun j _ => h j)
    (fun j _ => sub_le_self _ (timeBump p).nonneg)⟩

theorem screen_full {y : E4} (h : ∀ j, 4*w ≤ |clock i (y - x j)|) :
    screen x p i y = 1 := by
  unfold screen
  refine Finset.prod_eq_one fun j _ => ?_
  exact sub_eq_self.mpr ((timeBump p).zero_of_le_dist (by
    rw [dist_zero_right,Real.norm_eq_abs]; exact h j))

theorem screen_open {y : E4} (h : screen x p i y ≠ 0) :
    ∀ j, 3*w < |clock i (y - x j)| := by
  intro j
  by_contra! b
  apply h
  unfold screen
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  exact sub_eq_zero.mpr ((timeBump p).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact b)).symm

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.timeBump
#print axioms TargetEnclosingTest.clock
#print axioms TargetEnclosingTest.screen
#print axioms TargetEnclosingTest.screen_smooth
#print axioms TargetEnclosingTest.screen_unit
#print axioms TargetEnclosingTest.screen_full
#print axioms TargetEnclosingTest.screen_open
