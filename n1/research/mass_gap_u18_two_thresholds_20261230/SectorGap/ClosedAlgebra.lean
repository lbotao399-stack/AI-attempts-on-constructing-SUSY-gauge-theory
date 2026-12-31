import SectorGap.MixedAlgebra
import SectorGap.FourCharges

/-!
# The closed supercharge algebra in the selected physical frame

The ordered products exist simultaneously precisely on the domain
of the Hamiltonian. The momentum operators are the Hilbert adjoints
of the physical lower-index generators, with equality of domains.
-/

noncomputable section
open Filter GoT GoT.Ward XuGap
open scoped InnerProductSpace LinearPMap ComplexConjugate Topology
namespace SectorGap.Charges
variable {T : Theory} (A : Continuum T)

/-- This partial map uses the original GoT smooth space and generators. -/
def original (T : Theory) (j : Fin 4) : T.H →ₗ.[ℂ] T.H :=
  ⟨T.U.smooth,T.U.smooth.subtype.comp ((if j = 0 then 1 else -1 : ℂ) • T.U.P j)⟩

theorem actual (j : Fin 4) : translationOp A.M.Z j = original T j := by
  apply LinearPMap.ext A.M.smooth
  intro x hx _
  exact momentum A j ⟨x,hx⟩

theorem actual_time (x : T.H) :
    (∃ y z, Twice A.M.Z x y z) ↔ x ∈ (original T 0)†.domain := by
  rw [← actual A 0]
  exact product_domain A.M.Z x

structure Closed (A : Continuum T) : Prop where
  translations : ∀ j, translationOp A.M.Z j = original T j
  self : ∀ j, Essential (original T j)
  domain : ∀ x, (∃ y z, Twice A.M.Z x y z) ↔ x ∈ (original T 0)†.domain
  all : ∀ x y z, Twice A.M.Z x y z →
    ∃ p : Fin 4 → T.H, (∀ j, ∃ h : x ∈ (original T j)†.domain,
      (original T j)† ⟨x,h⟩ = p j) ∧ Mixed z p ∧ squares z = 64 * ‖p 0‖^2

theorem closed : Closed A := by
  refine ⟨actual A,fun j => ?_,actual_time A,fun x y z g => ?_⟩
  · rw [← actual A j]
    exact translation_essential A.M.Z j
  · refine ⟨lower A.M.Z (time_of_twice A.M.Z g),?_,mixed A.M.Z g,product_cost A.M.Z g⟩
    intro j
    rw [← actual A j]
    exact ⟨component_domain A.M.Z j (time_of_twice A.M.Z g),rfl⟩

end SectorGap.Charges

#print axioms SectorGap.Charges.actual
#print axioms SectorGap.Charges.actual_time
#print axioms SectorGap.Charges.closed
