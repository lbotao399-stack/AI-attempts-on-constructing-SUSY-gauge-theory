import TargetEnclosingTest.Angle

/-! A partition over the frame list by ordered selection. No denominator is used, even outside the collar. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
theorem cascade {k : ℕ} (t : Finset (Fin k)) (f : Fin k → ℝ) :
    (∑ i ∈ t, f i * ∏ j ∈ t.filter (· < i), (1-f j)) =
      1 - ∏ i ∈ t, (1-f i) := by
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert a t l ih =>
    have m : a ∉ t := fun h => (lt_irrefl a) (l a h)
    rw [Finset.sum_insert m, Finset.prod_insert m,Finset.filter_insert,
      if_neg (lt_irrefl a),Finset.filter_true_of_mem l]
    have e : (∑ i ∈ t, f i * ∏ j ∈ (insert a t).filter (· < i), (1-f j)) =
        ∑ i ∈ t, f i * ∏ j ∈ t.filter (· < i), (1-f j) := by
      refine Finset.sum_congr rfl fun i h => ?_
      rw [Finset.filter_insert,if_neg (l i h).not_gt]
    rw [e,ih]
    ring

def patch (x : J → E4) {w : ℝ} (p : 0 < w) (i : Fin (menu J)) (y : E4) : ℝ :=
  screen x p i y * ∏ k ∈ Finset.univ.filter (· < i), (1 - screen x p k y)

variable {x : J → E4} {w : ℝ} (p : 0 < w) (i : Fin (menu J))

theorem patch_smooth : ContDiff ℝ ∞ (patch x p i) := by
  unfold patch
  exact (screen_smooth p i).mul (contDiff_prod fun j _ =>
    contDiff_const.sub (screen_smooth p j))

theorem patch_nonneg (y : E4) : 0 ≤ patch x p i y :=
  mul_nonneg (screen_unit p i y).1 (Finset.prod_nonneg fun j _ =>
    sub_nonneg.mpr (screen_unit p j y).2)

theorem patch_sum {y : E4} (h : ∃ j : Fin (menu J), ∀ u, 4*w ≤ |clock j (y - x u)|) :
    ∑ i, patch x p i y = 1 := by
  obtain ⟨j,l⟩ := h
  unfold patch
  rw [cascade Finset.univ (fun z => screen x p z y),
    Finset.prod_eq_zero (Finset.mem_univ j) (sub_eq_zero.mpr (screen_full p j l).symm),sub_zero]

theorem patch_support {y : E4} (b : y ∈ tsupport (patch x p i)) (j : J) :
    3*w ≤ |clock i (y - x j)| := by
  have c : Continuous (fun z => |clock i (z - x j)|) :=
    ((PiLp.continuous_apply 2 _ (0:I4)).comp
      ((frame i).continuous.comp (continuous_id.sub continuous_const))).abs
  refine closure_minimal ?_ (isClosed_le continuous_const c) b
  intro z a
  have n : screen x p i z ≠ 0 := fun e => a (by simp [patch,e])
  exact (screen_open p i n j).le

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.cascade
#print axioms TargetEnclosingTest.patch
#print axioms TargetEnclosingTest.patch_smooth
#print axioms TargetEnclosingTest.patch_nonneg
#print axioms TargetEnclosingTest.patch_sum
#print axioms TargetEnclosingTest.patch_support
