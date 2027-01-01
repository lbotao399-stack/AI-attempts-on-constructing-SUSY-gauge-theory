import TargetBareClover.Freedom
import TargetBareTransport.Fixed

/-! A rotation average on all bare spectators. It preserves every admissible map and imposes no truncation of the bare algebra. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open BareArray
attribute [local instance] lifts

abbrev Mixing := Bare →ₗ[ℂ] Bare

def rotated (m : Mixing) (g : G angles) : Mixing :=
  (maps.t g⁻¹).comp (m.comp (maps.t g))

def orbit (m : Mixing) : Mixing :=
  (Fintype.card (G angles) : ℂ)⁻¹ • ∑ g : G angles, rotated m g

theorem orbit_apply (m : Mixing) (v : Bare) :
    orbit m v = (Fintype.card (G angles) : ℂ)⁻¹ • ∑ g : G angles, rotated m g v := by
  simp only [orbit,LinearMap.smul_apply,LinearMap.sum_apply]

theorem orbit_fixed {m : Mixing} (h : allowed m) : orbit m = m := by
  have e (g : G angles) (v : Bare) : rotated m g v = m v := by
    have d : m (maps.t g v) = maps.t g (m v) :=
      (maps.turned g _ _).mp (h _ _ g.property _ _ ((maps.turned g _ _).mpr rfl))
    rw [rotated,LinearMap.comp_apply,LinearMap.comp_apply,d,undo_turn]
  have k : (Fintype.card (G angles) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext v
  rw [orbit_apply]
  simp only [e,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ k]

theorem orbit_action (m : Mixing) (h : G angles) (v : Bare) :
    orbit m (maps.t h v) = maps.t h (orbit m v) := by
  have e (g : G angles) :
      rotated m g (maps.t h v) = maps.t h (rotated m (g*h) v) := by
    simp only [rotated,LinearMap.comp_apply,mul_inv_rev,maps.t_mul]
    rw [← LinearMap.comp_apply (maps.t h),← maps.t_mul,mul_inv_cancel,maps.t_one,LinearMap.id_apply]
  rw [orbit_apply,orbit_apply,map_smul,map_sum]
  simp only [e]
  exact congrArg (fun x => (Fintype.card (G angles) : ℂ)⁻¹ • x)
    (Equiv.sum_comp (Equiv.mulRight h) fun g => maps.t h (rotated m g v))

theorem orbit_allowed (m : Mixing) : allowed (orbit m) := by
  intro A B h v w k
  let g : G angles := ⟨(A,B),h⟩
  rw [(maps.turned g _ _).mp k]
  exact (maps.turned g _ _).mpr (orbit_action m g v)

end
end TargetBareClover

#print axioms TargetBareClover.Mixing
#print axioms TargetBareClover.rotated
#print axioms TargetBareClover.orbit
#print axioms TargetBareClover.orbit_apply
#print axioms TargetBareClover.orbit_fixed
#print axioms TargetBareClover.orbit_action
#print axioms TargetBareClover.orbit_allowed
