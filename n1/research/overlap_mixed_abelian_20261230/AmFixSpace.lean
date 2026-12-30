import AmClaim
import GoT.Lib.Move

/-!
# Closed invariant subspace of a spacetime translation representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

def fixedSpace (T : Theory) : Submodule ℂ T.H where
  carrier := {v | Fixed T v}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {x y} hx hy t => (map_add (T.U.trans t) x y).trans (congrArg₂ (· + ·) (hx t) (hy t))
  smul_mem' := fun c x hx t => (map_smul (T.U.trans t) c x).trans (congrArg (c • ·) (hx t))

theorem closed (T : Theory) : IsClosed (fixedSpace T : Set T.H) := by
  have r : (fixedSpace T : Set T.H) = ⋂ x : E4, {v | T.U.trans x v = v} :=
    by ext v;rw [Set.mem_iInter];rfl
  rw [r]
  exact isClosed_iInter fun x => isClosed_eq (T.U.trans x).continuous continuous_id

theorem proj_exists (T : Theory) : ∀ x : T.H, ∃ z : T.H, Fixed T z ∧
    ∀ u : T.H, Fixed T u → ⟪u,z⟫_ℂ = ⟪u,x⟫_ℂ := by
  haveI : CompleteSpace (fixedSpace T) := (closed T).completeSpace_coe
  intro x
  refine ⟨_,(Submodule.orthogonalProjection (fixedSpace T) x).2,?_⟩
  intro u h
  exact (Submodule.inner_orthogonalProjection_eq_of_mem_left (fixedSpace T) ⟨u,h⟩ x)

#print axioms MixedVacuum.fixedSpace
#print axioms MixedVacuum.closed
#print axioms MixedVacuum.proj_exists
end MixedVacuum
