import VcMaxClaim

/-!
# The finite Hilbert direct sum and diagonal action
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace InvariantClosure
variable {T : Theory}


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {n : ℕ}

abbrev Tuple (H : Type) [NormedAddCommGroup H] (n : ℕ) :=
  PiLp 2 (fun _ : Fin n => H)

def ev (i : Fin n) : Tuple H n →L[ℂ] H :=
  PiLp.proj 2 (𝕜 := ℂ) (fun _ : Fin n => H) i

def diag (n : ℕ) (A : H →L[ℂ] H) : Tuple H n →L[ℂ] Tuple H n :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : Fin n => A.comp (ev i)))

omit [CompleteSpace H] in
theorem diag_eval (A : H →L[ℂ] H) (v : Tuple H n) (i : Fin n) :
    diag n A v i = A (v i) := rfl

theorem diag_adj (A : H →L[ℂ] H) (w v : Tuple H n) :
    ⟪w,diag n A v⟫_ℂ = ⟪diag n A.adjoint w,v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => (ContinuousLinearMap.adjoint_inner_left A (v i) (w i)).symm

omit [CompleteSpace H] in
theorem diag_comp (A B : H →L[ℂ] H) (x : Tuple H n) :
    diag n (A.comp B) x = diag n A (diag n B x) := rfl

#print axioms InvariantClosure.Tuple
#print axioms InvariantClosure.ev
#print axioms InvariantClosure.diag
#print axioms InvariantClosure.diag_eval
#print axioms InvariantClosure.diag_adj
#print axioms InvariantClosure.diag_comp
end InvariantClosure
