import TargetEnclosingTest.Gap

/-! One of the four coordinate spreads is at least half of any witnessed distance. Use its upper side for the positive translation. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
theorem axis_spread (x : J → E4) (i j : J) {R : ℝ} (h : R ≤ dist (x i) (x j)) :
    ∃ a u v, R/2 ≤ x v a - x u a := by
  by_contra! f
  have s : (∑ k, ‖(x i - x j) k‖ ^ 2) < ∑ _ : I4, (R/2)^2 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro k _
    have t : ‖(x i - x j) k‖ < R/2 := by
      rw [PiLp.sub_apply,Real.norm_eq_abs,abs_lt]
      exact ⟨by linarith [f k i j],f k j i⟩
    exact pow_lt_pow_left₀ t (norm_nonneg _) (by decide)
  rw [← EuclideanSpace.norm_sq_eq,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at s
  rw [dist_eq_norm] at h
  norm_num at s
  nlinarith [norm_nonneg (x i-x j),f 0 i i]

def aspect (J : Type*) [Fintype J] : ℝ := 2*((Fintype.card J : ℝ)-1)

def Split (x : J → E4) (g : ℝ) (a : I4) (A : Finset J) : Prop :=
  A.Nonempty ∧ (∃ u, u ∉ A) ∧ ∀ z ∈ A, ∀ w ∉ A, g ≤ x z a - x w a

theorem split_axis (x : J → E4) {R : ℝ} (hR : 0 < R)
    (edge : ∃ i j, R ≤ dist (x i) (x j)) :
    2 ≤ aspect J ∧ ∃ a A, Split x (R / aspect J) a A := by
  obtain ⟨i,j,p⟩ := edge
  have n : 1 < (Fintype.card J : ℝ) := by
    have t : i ≠ j := fun e => by subst j; simp at p; exact hR.not_ge p
    exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨i,j,t⟩
  have c : 2 ≤ (Fintype.card J : ℝ) := by
    exact_mod_cast (show 1 < Fintype.card J by exact_mod_cast n)
  have h : 2 ≤ aspect J := by unfold aspect; linarith
  refine ⟨h,?_⟩
  obtain ⟨a,u,v,w⟩ := axis_spread x i j p
  exact ⟨a,coordinate_gap (fun z => x z a) u v (R / aspect J)
    (by have : 0 < aspect J := by linarith
        positivity) (by dsimp; linarith) (by
      calc
        _ = R/2 := by unfold aspect; field_simp [sub_ne_zero.mpr (ne_of_gt n)]
        _ ≤ _ := w)⟩

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.axis_spread
#print axioms TargetEnclosingTest.aspect
#print axioms TargetEnclosingTest.Split
#print axioms TargetEnclosingTest.split_axis
