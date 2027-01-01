import TargetBareClover.Retraction
import TargetReconstruction.Bare.Array
import TargetReconstruction.Bare.Labels
import TargetReconstruction.Bare.Adjoint

/-! Action on the actual image by the finite spin lifts. The group includes both lifts of a rotation. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open BareArray
variable {C : Angles} (D : Maps C)
theorem angles : Angles := ⟨angleMatrix,angleEntries,angleGroup⟩

def maps : Maps angles :=
  (maps_exist angles (bareTurnMap_of angleMatrix angleEntries angleGroup)
    (bareAdjointMap_of angleMatrix angleEntries angleGroup) labelGroup symmetricStable).some

theorem finite_angles (c : Angles) : Finite (G c) :=
  c.group.2.2.2.2.to_subtype

theorem rotate_image (g : G C) (u : Field → ℂ) :
    D.t g (reference u) = reference (labelTurn g.val.1 g.val.2 (mat g) u) :=
  ((D.turned g _ _).mp (equivariant _ _ _ g.property (turns g) u)).symm

theorem turn_mem (g : G C) {v : Bare} (h : v ∈ LinearMap.range reference) :
    D.t g v ∈ LinearMap.range reference := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨_,(rotate_image D g u).symm⟩

theorem reflect_mem {v : Bare} (h : v ∈ LinearMap.range reference) :
    D.j v ∈ LinearMap.range reference := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨_,(D.reflected _ _).mp (reflected u)⟩

theorem undo_turn (g : G C) (v : Bare) : D.t g⁻¹ (D.t g v) = v := by
  rw [← LinearMap.comp_apply,← D.t_mul,inv_mul_cancel,D.t_one,LinearMap.id_apply]

end
end TargetBareClover

#print axioms TargetBareClover.angles
#print axioms TargetBareClover.maps
#print axioms TargetBareClover.finite_angles
#print axioms TargetBareClover.rotate_image
#print axioms TargetBareClover.turn_mem
#print axioms TargetBareClover.reflect_mem
#print axioms TargetBareClover.undo_turn
