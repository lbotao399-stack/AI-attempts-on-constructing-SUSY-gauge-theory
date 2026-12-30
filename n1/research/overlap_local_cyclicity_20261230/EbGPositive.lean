import EbGGlue
import EbGRates
import FdContactEnd

/-! Adjoints and spatial transport can be tested separately at every positive
width and then passed to the same unique field. -/
noncomputable section
open Filter Topology Set
open scoped SchwartzMap ComplexConjugate NNReal InnerProductSpace
open GoT GoT.Theory FieldReconstruction ChiralValues OsReflection
open WordShift SlabTransfer SlabCoefficients SlabTrace
namespace SlabGluing
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {A : ℕ → SpatialKernel T I}
variable {P : tangent → I → I} {J : SpatialKernel T I}

theorem star (r : Retreat C) (a : Joins C A J) (h : ∀ n, SpatialStar (A n)) :
    SpatialStar J := by
  intro V f g c e i j
  obtain ⟨n,u,v,rfl,rfl⟩ := simultaneous_retreat r j i
  rw [a,a]
  exact h n V f g c e v u

theorem transport (r : Retreat C) (a : Joins C A J)
    (p : ∀ x t i, P x (C t i) = C t (P x i)) (h : ∀ n, GridTransport P (A n)) :
    GridTransport P J := by
  intro x V f g c e i j
  obtain ⟨n,u,v,rfl,rfl⟩ := simultaneous_retreat r j i
  rw [p,p,a,a]
  exact h n x V f g c e v u

theorem positive : PositiveClaim := by
  intro T B I E G P C A s d g r u m k p q h y z
  obtain ⟨J,a,j⟩ := (glue C A r k).mp q
  have b := coefficients d g r u h a
  have c := coefficient_grid B G C E J g u b
  have f := star r a y
  have t := transport r a p z
  exact ⟨J,⟨a,b,c.1,f,t,dyadic_field B C E J s d g r c.2 f (grid_move m t)⟩,fun _ i => j _ i.1⟩

#print axioms SlabGluing.star
#print axioms SlabGluing.transport
#print axioms SlabGluing.positive
end SlabGluing
