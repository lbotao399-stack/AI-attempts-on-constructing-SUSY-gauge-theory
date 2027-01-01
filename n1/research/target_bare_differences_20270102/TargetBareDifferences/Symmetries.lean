import TargetBareDifferences.Vectors
import TargetReconstruction.Bare.Adjoint

/-! Both lifts on the infinite exterior algebra intertwine the doubled translation. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

def rot (M : Mat) (A B : SL2) : SpinRead :=
  (turnGluinos M (liftSpin A B)).toAddMonoidHom

theorem rotate_ok (M : Mat) (A B : SL2) : Compatible M (rot M A B) := by
  constructor
  · exact fun c _ v => map_smul (turnGluinos M (liftSpin A B)) c v
  · intro z v
    let R := turnGluinos M (liftSpin A B)
    have h : R.comp (moveOdd z) = (moveOdd (M *ᵥ z)).comp R := by
      apply ExteriorAlgebra.hom_ext
      apply Finsupp.basisSingleOne.ext
      intro q
      change R (moveOdd z (bareGluino q)) = moveOdd (M *ᵥ z) (R (bareGluino q))
      simp only [R, BareTurned.gluino, slide_generator, map_sum, map_smul, mulVec_add]
    exact DFunLike.congr_fun h v

theorem adjoint_ok {τ : BareAdjoint.Anti} (h : IsAdjoint τ) :
    Compatible flipMatrix τ.toAddMonoidHom := by
  constructor
  · intro c hc v
    change τ (c • v) = c • τ v
    rw [map_smulₛₗ, hc]
  · intro z v
    change τ (moveOdd z v) = moveOdd (flipMatrix *ᵥ z) (τ v)
    induction v using BareAdjoint.induction with
    | one => rw [map_one, h.one, map_one]
    | gen y α a =>
      simp only [slide_generator, h.gluino, map_sum, map_smul, mulVec_add]
    | smul r x hx => rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hx]
    | mul x y hx hy => rw [map_mul, h.mul, h.mul, map_mul, hx, hy]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem turn_iff {M : Mat} {A B : SL2} (ht : Turns A B (M.map Int.cast)) (v v' : Bare) :
    BareTurned A B v v' ↔ related M (rot M A B) v v' := by
  refine ⟨fun hv => hv M ht, ?_⟩
  intro hv T hT
  obtain rfl := BareAdjoint.turns_unique ht hT
  exact hv

theorem reflection_iff {τ : BareAdjoint.Anti} (h : IsAdjoint τ) (v v' : Bare) :
    BareReflected v v' ↔ related flipMatrix τ.toAddMonoidHom v v' := by
  refine ⟨fun hv => hv τ h, ?_⟩
  intro hv σ hσ U V hvv
  exact (hv _ _ hvv).trans (BareAdjoint.unique h hσ _)

end
end TargetBareDifferences

#print axioms TargetBareDifferences.rot
#print axioms TargetBareDifferences.rotate_ok
#print axioms TargetBareDifferences.adjoint_ok
#print axioms TargetBareDifferences.turn_iff
#print axioms TargetBareDifferences.reflection_iff
