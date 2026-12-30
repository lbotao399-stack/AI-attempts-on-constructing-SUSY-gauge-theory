import FdPlaneClaim

/-!
# Unit grid sums of coordinate derivatives on three-space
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

def gridPoint (k : ℤ × ℤ × ℤ) : Fin 3 → ℝ := ![(k.1 : ℝ),(k.2.1 : ℝ),(k.2.2 : ℝ)]

def cellValues (j : ℕ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) (k : ℤ × ℤ × ℤ) : Set ℝ :=
  insert 0 {r | ∃ x : Fin 3 → ℝ, ‖x - gridPoint k‖ ≤ 1 ∧ ∃ n ≤ j,
    ∃ a : Fin n → Fin 3, r = ‖iteratedFDeriv ℝ n g x
      (fun i => Pi.single (a i) (1 : ℝ))‖}

def cellPeak (j : ℕ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) (k : ℤ × ℤ × ℤ) : ℝ :=
  sSup (cellValues j g k)

def gridMass (j : ℕ) (g : SchwartzMap (Fin 3 → ℝ) ℂ) : ℝ :=
  ∑' k, cellPeak j g k

def GridClaim : Prop :=
  ∀ j, ∃ (C : ℝ) (P : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ g : SchwartzMap (Fin 3 → ℝ) ℂ,
    (∀ k, BddAbove (cellValues j g k)) ∧ Summable (cellPeak j g) ∧
      0 ≤ gridMass j g ∧ gridMass j g ≤ C * P.sup (schwartzSeminormFamily ℂ (Fin 3 → ℝ) ℂ) g

#print axioms FieldReconstruction.gridPoint
#print axioms FieldReconstruction.cellValues
#print axioms FieldReconstruction.cellPeak
#print axioms FieldReconstruction.gridMass
#print axioms FieldReconstruction.GridClaim
end FieldReconstruction
