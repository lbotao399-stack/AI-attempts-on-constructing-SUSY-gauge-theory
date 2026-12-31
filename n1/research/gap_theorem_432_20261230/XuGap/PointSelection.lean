import XuGap.BoostSelection
import XuGap.DottedSpin

/-!
# From the Euclidean mean to an even weight-two primitive

The mean is taken on both sides of the separated first descent.
Use the rotation identity before contracting the undotted component.
The projection of the primitive takes place only after contraction.
-/

open Filter

noncomputable section

namespace XuGap

variable {V I Z T W J : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]
  {P : Separated I V} {D : DottedSpin V Z} {R : RotationFields V}
  {φ : T →ₗ[ℂ] V →ₗ[ℂ] W}

def meanComponent (F : FinitePart) (U : Fin 2 → AngularWord P Unit)
    (u : Fin 2 → ℂ) : V := ∑ i, u i • (U i).part F ()

end XuGap
