import TargetBareClover.Action

/-! Average conjugates of the explicit retraction, over the full group of spin lifts. -/

namespace TargetBareClover
open TargetReconstruction Paper
open TargetReconstruction.BareTurned
noncomputable section

open BareArray
variable {C : Angles} (D : Maps C)
abbrev lifts (c : Angles) : Fintype (G c) :=
  letI := finite_angles c
  Fintype.ofFinite _

attribute [local instance] lifts

def conjugated (g : G C) : Bare →ₗ[ℂ] Bare :=
  (D.t g⁻¹).comp (projection.comp (D.t g))

theorem conjugated_fixed (g : G C) (u : Field → ℂ) :
    conjugated D g (reference u) = reference u := by
  change D.t g⁻¹ (projection (D.t g (reference u))) = _
  rw [rotate_image,reconstruct,← rotate_image,undo_turn]

def averageTurn : Bare →ₗ[ℂ] Bare :=
  (Fintype.card (G C) : ℂ)⁻¹ • ∑ g : G C, conjugated D g

theorem averageTurn_apply (v : Bare) :
    averageTurn D v = (Fintype.card (G C) : ℂ)⁻¹ • ∑ g : G C, conjugated D g v := by
  simp only [averageTurn,LinearMap.smul_apply,LinearMap.sum_apply]

theorem averageTurn_fixed (u : Field → ℂ) :
    averageTurn D (reference u) = reference u := by
  have hc : (Fintype.card (G C) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [averageTurn_apply]
  simp only [conjugated_fixed,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hc]

theorem averageTurn_mem (v : Bare) :
    averageTurn D v ∈ LinearMap.range reference := by
  rw [averageTurn_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ =>
    turn_mem D g⁻¹ (into_image (D.t g v)))

theorem conjugated_mul (g h : G C) (v : Bare) :
    conjugated D g (D.t h v) = D.t h (conjugated D (g*h) v) := by
  simp only [conjugated,LinearMap.comp_apply,mul_inv_rev,D.t_mul]
  rw [← LinearMap.comp_apply (D.t h),← D.t_mul,mul_inv_cancel,D.t_one,LinearMap.id_apply]

theorem averageTurn_commutes (h : G C) (v : Bare) :
    averageTurn D (D.t h v) = D.t h (averageTurn D v) := by
  rw [averageTurn_apply,averageTurn_apply,map_smul,map_sum]
  simp only [conjugated_mul]
  exact congrArg (fun x => (Fintype.card (G C) : ℂ)⁻¹ • x)
    (Equiv.sum_comp (Equiv.mulRight h) fun g => D.t h (conjugated D g v))

end
end TargetBareClover

#print axioms TargetBareClover.lifts
#print axioms TargetBareClover.conjugated
#print axioms TargetBareClover.conjugated_fixed
#print axioms TargetBareClover.averageTurn
#print axioms TargetBareClover.averageTurn_apply
#print axioms TargetBareClover.averageTurn_fixed
#print axioms TargetBareClover.averageTurn_mem
#print axioms TargetBareClover.conjugated_mul
#print axioms TargetBareClover.averageTurn_commutes
