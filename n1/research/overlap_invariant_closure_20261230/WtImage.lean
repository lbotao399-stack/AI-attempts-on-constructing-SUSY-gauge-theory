import WtOrbit

/-!
# Extraction of one common polynomial for finitely many vectors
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

theorem approximate
    (h : ∀ n : ℕ, ∀ x : Tuple T.H n, diag n z x ∈ (orbit T E x).topologicalClosure) :
    SOT T E z := by
  intro n v ε hε
  let x := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => T.H)).symm v
  have p : diag n z x ∈ closure ((orbit T E x : Set (Tuple T.H n))) := h n x
  obtain ⟨b,⟨y,q,rfl⟩,e⟩ := Metric.mem_closure_iff.mp p ε hε
  refine ⟨y,q,?_⟩
  intro i
  rw [dist_eq_norm] at e
  exact (PiLp.norm_apply_le (diag n z x - diag n y x) i).trans_lt e

#print axioms InvariantClosure.approximate
end InvariantClosure
