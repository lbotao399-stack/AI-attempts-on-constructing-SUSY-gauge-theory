import FdTraceCell

/-!
# Subadditivity and homogeneity of each spatial cube seminorm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate
namespace FieldReconstruction
variable {T : Theory}

theorem cell_member (g : SchwartzMap (Fin 3 → ℝ) ℂ) {j : ℕ} {k : ℤ × ℤ × ℤ}
    {x : Fin 3 → ℝ} (h : ‖x-gridPoint k‖ ≤ 1) {n : ℕ} (p : n ≤ j) (a : Fin n → Fin 3) :
    ‖iteratedFDeriv ℝ n g x (fun i => Pi.single (a i) (1 : ℝ))‖ ≤ cellPeak j g k :=
  le_csSup ⟨_,cell_bound j g k⟩ (Or.inr ⟨x,h,n,p,a,rfl⟩)

theorem cell_add (j : ℕ) (g f : SchwartzMap (Fin 3 → ℝ) ℂ) (k : ℤ × ℤ × ℤ) :
    cellPeak j (g+f) k ≤ cellPeak j g k + cellPeak j f k := by
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  rintro r (rfl|⟨x,h,n,p,a,rfl⟩)
  · exact add_nonneg (cell_nonnegative _ _ _) (cell_nonnegative _ _ _)
  · change ‖iteratedFDeriv ℝ n (⇑g + ⇑f) x _‖ ≤ _
    rw [iteratedFDeriv_add_apply (g.smooth _).contDiffAt (f.smooth _).contDiffAt,
      ContinuousMultilinearMap.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (cell_member g h p a) (cell_member f h p a))

theorem cell_smul (j : ℕ) (c : ℂ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) (k : ℤ × ℤ × ℤ) :
    cellPeak j (c • g) k ≤ ‖c‖ * cellPeak j g k := by
  refine csSup_le ⟨0,Set.mem_insert _ _⟩ ?_
  rintro r (rfl|⟨x,h,n,p,a,rfl⟩)
  · exact mul_nonneg (norm_nonneg _) (cell_nonnegative _ _ _)
  · change ‖iteratedFDeriv ℝ n (c • ⇑g) x _‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (g.smooth _).contDiffAt,
      ContinuousMultilinearMap.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (cell_member g h p a) (norm_nonneg _)

#print axioms FieldReconstruction.cell_member
#print axioms FieldReconstruction.cell_add
#print axioms FieldReconstruction.cell_smul
end FieldReconstruction
