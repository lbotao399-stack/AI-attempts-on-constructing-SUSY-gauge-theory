import WtStmt

/-!
# Strong approximation implies weak approximation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {E : T.H → T.U.smooth} {z y : T.H →L[ℂ] T.H}

theorem weak_of_strong (h : SOT T E z) : WOT T E z := by
  intro n v w ε hε
  let M := ∑ i, ‖w i‖
  have a : 0 ≤ M := Finset.sum_nonneg fun i _ => norm_nonneg _
  have b : 0 < M + 1 := by linarith
  obtain ⟨y,p,q⟩ := h n v (ε / (M+1)) (div_pos hε b)
  refine ⟨y,p,?_⟩
  intro i
  have c : ‖w i‖ ≤ M := Finset.single_le_sum (f := fun j => ‖w j‖)
    (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  rw [← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans_lt
    ((mul_le_mul_of_nonneg_right (show ‖w i‖ ≤ M + 1 by linarith) (norm_nonneg _)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ b).mp (q i)))

#print axioms InvariantClosure.weak_of_strong
end InvariantClosure
