import FdTracePartial
import FdTraceWeight

/-!
# Absolute convergence and a six-power Schwartz bound for the grid sum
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

theorem cell_bound (j : ℕ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) (k : ℤ × ℤ × ℤ) :
    (gridDen k)⁻¹ * (4096 * gridMax j g) ∈ upperBounds (cellValues j g k) := by
  have p := grid_positive k
  have q : 0 ≤ gridMax j g := apply_nonneg _ _
  rintro r (rfl|⟨x,h,n,d,a,rfl⟩)
  · positivity
  · rw [le_inv_mul_iff₀ p]
    exact (mul_le_mul_of_nonneg_right (grid_radius h) (norm_nonneg _)).trans
      (grid_partial g x d a)

theorem cell_nonnegative (j : ℕ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) (k : ℤ × ℤ × ℤ) :
    0 ≤ cellPeak j g k :=
  le_csSup ⟨_,cell_bound j g k⟩ (Set.mem_insert _ _)

theorem cell_control (j : ℕ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) (k : ℤ × ℤ × ℤ) :
    cellPeak j g k ≤ (gridDen k)⁻¹ * (4096 * gridMax j g) :=
  csSup_le ⟨0,Set.mem_insert _ _⟩ (cell_bound j g k)

theorem grid_control : GridClaim := by
  intro j
  have p : 0 ≤ ∑' k, (gridDen k)⁻¹ := tsum_nonneg (fun k => inv_nonneg.mpr (grid_positive k).le)
  refine ⟨(∑' k, (gridDen k)⁻¹) * 4096,Finset.Iic (6,j),by positivity,fun g => ?_⟩
  have b := grid_summable.mul_right (4096 * gridMax j g)
  have d := Summable.of_nonneg_of_le (cell_nonnegative j g) (cell_control j g) b
  refine ⟨fun k => ⟨_,cell_bound j g k⟩,d,tsum_nonneg (cell_nonnegative j g),
    (d.tsum_le_tsum (cell_control j g) b).trans_eq ?_⟩
  rw [tsum_mul_right,← mul_assoc]
  rfl

#print axioms FieldReconstruction.cell_bound
#print axioms FieldReconstruction.cell_nonnegative
#print axioms FieldReconstruction.cell_control
#print axioms FieldReconstruction.grid_control
end FieldReconstruction
