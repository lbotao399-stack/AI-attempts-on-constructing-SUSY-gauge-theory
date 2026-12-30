import WtAmp
import WtRules

/-!
# The finite tuple orbit as a linear subspace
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
variable {n : ℕ}

def orbit (T : Theory) (E : T.H → T.U.smooth) (x : Tuple T.H n) :
    Submodule ℂ (Tuple T.H n) where
  carrier := {v | ∃ A, Poly T E A ∧ diag n A x = v}
  zero_mem' := ⟨0,zero_poly E,PiLp.ext fun _ => rfl⟩
  add_mem' := by
    rintro v w ⟨A,p,rfl⟩ ⟨B,q,rfl⟩
    exact ⟨A+B,add_poly p q,PiLp.ext fun _ => rfl⟩
  smul_mem' := by
    rintro a v ⟨A,p,rfl⟩
    exact ⟨a • A,smul_poly p a,PiLp.ext fun _ => rfl⟩

theorem stable (h : Poly T E z) (x : Tuple T.H n)
    (v : Tuple T.H n) (p : v ∈ (orbit T E x).topologicalClosure) :
    diag n z v ∈ (orbit T E x).topologicalClosure := by
  let K := orbit T E x
  have k : K ≤ K.topologicalClosure.comap (diag n z).toLinearMap := by
    rintro w ⟨A,q,rfl⟩
    exact K.le_topologicalClosure ⟨_,mul_poly h q,diag_comp z A x⟩
  exact K.topologicalClosure_minimal k (K.isClosed_topologicalClosure.preimage (diag n z).continuous) p

#print axioms InvariantClosure.orbit
#print axioms InvariantClosure.stable
end InvariantClosure
