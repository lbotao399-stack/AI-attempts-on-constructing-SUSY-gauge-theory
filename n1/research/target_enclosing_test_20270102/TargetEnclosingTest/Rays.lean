import TargetEnclosingTest.Axis
import TargetEnclosingTest.Neighborhood

/-! Translate exactly the upper part. Coordinates in the test are relative to a moving center. Positive and arbitrarily large translations are allowed. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
open scoped Classical

def move (A : Finset J) (x : J → E4) (a : I4) (s : ℝ) (i : J) : E4 :=
  x i + if i ∈ A then s • e a else 0

def centers (A : Finset J) (x : J → E4) (a : I4) (u : J) (s : ℝ) (i : J) : E4 :=
  move A x a s i - move A x a s u

def direction (a : I4) : I4 → ℂ := fun j => ((e a j : ℝ) : ℂ)

theorem coordinate (a : I4) (x y : E4) : x a - y a ≤ dist x y := by
  rw [dist_eq_norm]
  exact (le_abs_self _).trans (by simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) a)

theorem unit_direction (a : I4) : ‖e a‖ = 1 ∧ e a a = 1 := by
  simp [e,EuclideanSpace.single]

variable {x : J → E4} {a : I4} {g s : ℝ} {A : Finset J}

omit [Fintype J] in
theorem widening (h : Split x g a A) (u : J) (s : ℝ) :
    Cross A (centers A x a u s) (g+s) := by
  intro z hz w hw
  apply le_trans _ (coordinate a _ _)
  have b := h.2.2 z hz w hw
  simp only [centers, PiLp.sub_apply,move,if_pos hz,if_neg hw,PiLp.add_apply,PiLp.smul_apply,
    (unit_direction a).2,smul_eq_mul,mul_one,add_zero]
  linarith

theorem size {R : ℝ} (b : ∀ i j, dist (x i) (x j) ≤ R)
    {u : J} (hu : u ∈ A) (p : 0 ≤ s) (a : I4) :
    ‖centers A x a u s‖ ≤ R+s := by
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (dist_nonneg.trans (b u u)) p)]
  intro i
  simp only [centers,move,if_pos hu]
  have v := b i u
  rw [dist_eq_norm] at v
  by_cases h : i ∈ A
  · rw [if_pos h, add_sub_add_right_eq_sub]
    exact v.trans (le_add_of_nonneg_right p)
  · rw [if_neg h,add_zero,← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add v (by
      rw [norm_smul,Real.norm_of_nonneg p,(unit_direction a).1,mul_one]))

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.move
#print axioms TargetEnclosingTest.centers
#print axioms TargetEnclosingTest.direction
#print axioms TargetEnclosingTest.coordinate
#print axioms TargetEnclosingTest.unit_direction
#print axioms TargetEnclosingTest.widening
#print axioms TargetEnclosingTest.size
