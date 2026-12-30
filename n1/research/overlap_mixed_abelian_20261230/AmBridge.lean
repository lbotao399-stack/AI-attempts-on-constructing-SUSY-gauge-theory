import AmMove
import AmPairing

/-!
# Bounded weak commutants give paired invariant vectors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem id_single (s : Seed T) : Single T (1 : T.H →L[ℂ] T.H) := by
  intro V f g _ e v _ w _
  exact s.field_star V f g e v w

def image (s : Seed T) (h : Single T B) : T.U.smooth := ⟨B T.Ω,smooth_fixed (invariant s h)⟩

theorem move_image (s : Seed T) (h : Single T B) (p : A ∈ localPoly T) :
    B (A T.Ω : T.H) = (A (image s h) : T.H) := core s h (omega_mem T) rfl p

theorem pair_image (s : Seed T) (h : Single T B) :
    Paired T (B T.Ω) (B.adjoint T.Ω) := by
  refine ⟨invariant s h,invariant s (star_test s h),?_⟩
  intro A p D _ d
  rw [ContinuousLinearMap.adjoint_inner_left,move_image s h p,d]
  rfl

#print axioms MixedVacuum.id_single
#print axioms MixedVacuum.image
#print axioms MixedVacuum.move_image
#print axioms MixedVacuum.pair_image
end MixedVacuum
