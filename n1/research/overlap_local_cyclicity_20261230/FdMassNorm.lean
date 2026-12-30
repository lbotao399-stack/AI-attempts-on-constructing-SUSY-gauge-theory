import FdMassCell

/-!
# The exact grid mass is a seminorm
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

theorem mass_nonneg (j : ℕ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) : 0 ≤ gridMass j g :=
  tsum_nonneg (cell_nonnegative j g)

theorem mass_sum (j : ℕ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) : Summable (cellPeak j g) := by
  obtain ⟨_,_,-,a⟩ := grid_control j
  exact (a g).2.1

theorem mass_zero (j : ℕ) : gridMass j 0 = 0 := by
  obtain ⟨_,_,-,a⟩ := grid_control j
  exact le_antisymm (by simpa only [map_zero,mul_zero] using (a 0).2.2.2) (mass_nonneg _ _)

theorem mass_add (j : ℕ) (g f : SchwartzMap (Fin 3 → ℝ) ℂ) :
    gridMass j (g+f) ≤ gridMass j g + gridMass j f := by
  have a := mass_sum j g
  have b := mass_sum j f
  exact ((mass_sum j (g+f)).tsum_le_tsum (cell_add j g f) (a.add b)).trans_eq (a.tsum_add b)

theorem mass_smul (j : ℕ) (c : ℂ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) :
    gridMass j (c • g) ≤ ‖c‖ * gridMass j g := by
  refine ((mass_sum j (c • g)).tsum_le_tsum (cell_smul j c g)
    ((mass_sum j g).mul_left ‖c‖)).trans_eq ?_
  rw [tsum_mul_left]
  rfl

def spatialSeminorm (j : ℕ) : Seminorm ℂ (SchwartzMap (Fin 3 → ℝ) ℂ) :=
  Seminorm.ofSMulLE (gridMass j) (mass_zero j) (mass_add j) (mass_smul j)

#print axioms FieldReconstruction.mass_nonneg
#print axioms FieldReconstruction.mass_sum
#print axioms FieldReconstruction.mass_zero
#print axioms FieldReconstruction.mass_add
#print axioms FieldReconstruction.mass_smul
#print axioms FieldReconstruction.spatialSeminorm
end FieldReconstruction
