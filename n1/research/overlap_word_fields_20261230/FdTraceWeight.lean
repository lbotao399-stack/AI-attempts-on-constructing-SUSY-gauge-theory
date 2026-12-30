import FdTraceGrid

/-!
# A summable Cartesian majorant on the integer lattice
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

def lineWeight (n : ℤ) : ℝ := ((1 + |(n : ℝ)|)^2)⁻¹

def gridDen (k : ℤ × ℤ × ℤ) : ℝ :=
  (1 + |(k.1 : ℝ)|)^2 * ((1 + |(k.2.1 : ℝ)|)^2 * (1 + |(k.2.2 : ℝ)|)^2)

theorem line_summable : Summable lineWeight := by
  have h := (summable_nat_add_iff 1).mpr ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide))
  apply Summable.of_nat_of_neg
  · exact h.congr fun n => by simp [lineWeight,add_comm]
  · exact h.congr fun n => by simp [lineWeight,add_comm]

theorem grid_positive (k : ℤ × ℤ × ℤ) : 0 < gridDen k := by
  unfold gridDen
  positivity

theorem grid_summable : Summable (fun k => (gridDen k)⁻¹) := by
  have p : 0 ≤ lineWeight := fun n => by change 0 ≤ lineWeight n;unfold lineWeight;positivity
  have j := line_summable.mul_of_nonneg line_summable p p
  refine (line_summable.mul_of_nonneg j p (fun n => mul_nonneg (p _) (p _))).congr ?_
  intro k
  simp only [lineWeight,gridDen,mul_inv]

theorem grid_radius {x : Fin 3 → ℝ} {k : ℤ × ℤ × ℤ} (h : ‖x-gridPoint k‖ ≤ 1) :
    gridDen k ≤ (2 * (1 + ‖x‖))^6 := by
  have p (i : Fin 3) : 1 + |gridPoint k i| ≤ 2 * (1 + ‖x‖) := by
    have q := norm_sub_le x (x-gridPoint k)
    rw [sub_sub_cancel] at q
    have r := norm_le_pi_norm (gridPoint k) i
    rw [Real.norm_eq_abs] at r
    linarith [norm_nonneg x]
  have u : 1 + |(k.1 : ℝ)| ≤ 2 * (1+‖x‖) := p 0
  have v : 1 + |(k.2.1 : ℝ)| ≤ 2 * (1+‖x‖) := p 1
  have w : 1 + |(k.2.2 : ℝ)| ≤ 2 * (1+‖x‖) := p 2
  let z := 2 * (1+‖x‖)
  calc
    gridDen k ≤ z^2 * (z^2 * z^2) := by unfold gridDen z;gcongr
    _ = _ := by unfold z;ring

#print axioms FieldReconstruction.lineWeight
#print axioms FieldReconstruction.gridDen
#print axioms FieldReconstruction.line_summable
#print axioms FieldReconstruction.grid_positive
#print axioms FieldReconstruction.grid_summable
#print axioms FieldReconstruction.grid_radius
end FieldReconstruction
