import VcStar
import VcRestricted

/-!
# Recover the lifted bounded operator from its restriction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}

variable {z y B C : T.H →L[ℂ] T.H}
variable {A D X Y : Module.End ℂ T.U.smooth}

theorem agree (k : Corner T z) (h : Lifts T z B) :
    ∀ v, z v = B (proj T v) := fun v => (trim k v).symm.trans (h.2 _ (fixed_proj v)).symm

theorem lower (k : Corner T z) (h : Lifts T z B) : ‖z‖ ≤ ‖B‖ := by
  have e : z = restrict T B := ContinuousLinearMap.ext (agree k h)
  rw [e]
  exact restrict_norm T B

theorem characterize : Characterization := by
  intro T s E he B
  rw [proj_unique he]
  constructor
  · intro h
    refine ⟨restrict T B,restricted s h,fun _ => rfl,MixedVacuum.image s h,?_,fun A p => ?_⟩
    · change B (T.Ω : T.H) = B (proj T T.Ω)
      rw [self (T := T) (x := T.Ω) s.vacuum_trans]
    · exact core s h (omega_mem T) rfl p
  · rintro ⟨z,k,_,b,e,r⟩
    apply of_action s
    exact ⟨b,by rw [e];exact k.1 _,r⟩

#print axioms VacuumCorner.agree
#print axioms VacuumCorner.lower
#print axioms VacuumCorner.characterize
end VacuumCorner
