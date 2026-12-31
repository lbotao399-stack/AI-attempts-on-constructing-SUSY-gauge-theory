import ChargeLimit.ChannelStencil

/-! The reading equivalence is observable on centered stencils at any fixed nonzero step. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {t : ℂ} {P Q R P' Q' R' : Kernel}

theorem realize (ht : t ≠ 0) (P Q R : Kernel) (a b : ℂ) (u v : Covector)
    {F : Form} {H : Tensor ℂ} (hf : Alternates F) (hh : Hessian H) :
    measured t P Q R (affine a u) (affine b v) (potential F H) =
    symbol P Q R a b u v F H := by
  rw [measured,affine_zero,affine_zero,field_zero ht hf hh,second_zero ht hh,
    show diff t (affine a u) 0 = u from funext (diff_affine ht a u 0),
    show diff t (affine b v) 0 = v from funext (diff_affine ht b v 0)]

theorem measurement_iff (ht : t ≠ 0) :
    measured t P Q R = measured t P' Q' R' ↔ Agrees P Q R P' Q' R' := by
  constructor
  · intro he a b u v F H hf hh
    rw [← realize ht _ _ _ _ _ _ _ hf hh,← realize ht P' Q' R' _ _ _ _ hf hh,he]
  intro h
  funext f g A
  exact h _ _ _ _ _ _ (field_alt t A 0) (second_hessian t A)

theorem detect (ht : t ≠ 0) (hp : Skew P) (hq : Skew Q) (hp' : Skew P') (hq' : Skew Q') :
    measured t P Q R = measured t P' Q' R' ↔ P = P' ∧ Q = Q' ∧ Equivalent R R' :=
  (measurement_iff ht).trans (agrees_iff hp hq hp' hq')

end ChargeLimit.Channel
