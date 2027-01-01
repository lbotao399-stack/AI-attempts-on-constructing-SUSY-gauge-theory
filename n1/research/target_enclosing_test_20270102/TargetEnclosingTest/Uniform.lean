import TargetEnclosingTest.Centers

/-! Compactness after rescaling gives the derivative price, uniformly over arbitrary collisions, all radii and every subset of the moving labels. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
theorem compact_bound (A : Finset J) (a : I4 → ℂ) (i j k : I4) (t : List I4) (D : ℝ) :
    ∃ B : ℝ, ∀ x : J → E4, ‖x‖ ≤ D → ∀ y : E4,
      ‖jet t (tensor A x zero_lt_one a i j k) y‖ ≤ B := by
  have c := (isCompact_closedBall (0 : J → E4) D).prod
    (isCompact_closedBall (0 : E4) (1/4 + D))
  have l := (joint_tensor A a i j k).list t
  unfold Joint at l
  obtain ⟨b,h⟩ := c.exists_bound_of_continuousOn l.continuous.continuousOn
  refine ⟨max b 0,fun x q y => ?_⟩
  by_cases u : jet t (tensor A x zero_lt_one a i j k) y = 0
  · rw [u,norm_zero]; exact le_max_right _ _
  have m := jet_support t _ (subset_closure (show y ∈
    Function.support (jet t (tensor A x zero_lt_one a i j k)) from u))
  obtain ⟨w,_,e⟩ := band zero_lt_one a m
  rw [dist_eq_norm] at e
  have b' := (norm_le_norm_sub_add y (x w)).trans
    (add_le_add e ((norm_le_pi_norm x w).trans q))
  exact (h (x,y) ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using q,
    by simpa only [Metric.mem_closedBall,dist_zero_right] using b'⟩).trans (le_max_left _ _)

theorem all_jets (J : Type*) [Fintype J] (a : I4 → ℂ) (D : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (A : Finset J) (x : J → E4) (r : ℝ) (p : 0 < r),
      ‖x‖ ≤ D*r → ∀ i j k (t : List I4), t.length = n → ∀ y : E4,
      ‖jet t (tensor A x p a i j k) y‖ ≤ (r⁻¹)^n * B := by
  classical
  let Z := Finset J × I4 × I4 × I4 × (Fin n → I4)
  have f (z : Z) := compact_bound z.1 a z.2.1 z.2.2.1 z.2.2.2.1
    (List.ofFn z.2.2.2.2) D
  choose b h using f
  obtain ⟨B,v⟩ := Finite.bddAbove_range b
  refine ⟨max B 0,le_max_right _ _,?_⟩
  rintro A x r p u i j k t rfl y
  have c : ‖r⁻¹ • x‖ ≤ D := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,← div_eq_inv_mul]
    exact (div_le_iff₀ p).mpr u
  let z : Z := (A,i,j,k,t.get)
  rw [jet_scale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have g := (h z _ c (r⁻¹ • y)).trans
    ((show b z ≤ B from v (Set.mem_range_self z)).trans (le_max_left _ 0))
  simpa only [z,List.ofFn_get] using g

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.compact_bound
#print axioms TargetEnclosingTest.all_jets
