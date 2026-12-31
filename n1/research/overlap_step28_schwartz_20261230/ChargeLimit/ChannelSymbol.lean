import ChargeLimit.ChannelProbe

/-! Separation by first derivatives of the profile and spinor and second derivatives of the gauge potential. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def symbol (P Q R : Kernel) (a b : ℂ) (u v : Covector) (F : Form) (H : Tensor ℂ) :=
  b • applyTo P (tensor u F) + a • applyTo Q (tensor v F) +
    (a*b) • applyTo R (curl H)

def Agrees (P Q R P' Q' R' : Kernel) : Prop :=
  ∀ a b u v F H, Alternates F → Hessian H →
    symbol P Q R a b u v F H = symbol P' Q' R' a b u v F H

variable {P Q R P' Q' R' : Kernel}

lemma alt_zero : Alternates 0 := by intro r s; simp
lemma hess_zero : Hessian 0 := fun _ _ _ => rfl

lemma symbol_low (P Q R : Kernel) (H : Tensor ℂ) :
    symbol P Q R 1 1 0 0 0 H = applyTo R (curl H) := by
  have hx (T : Kernel) : applyTo T (tensor 0 0) = 0 := by simp [applyTo,tensor]
  simp [symbol,hx]

theorem agrees_iff (hp : Skew P) (hq : Skew Q) (hp' : Skew P') (hq' : Skew Q') :
    Agrees P Q R P' Q' R' ↔ P = P' ∧ Q = Q' ∧ Equivalent R R' := by
  constructor
  · intro he
    refine ⟨ext_tensor hp hp' ?_,ext_tensor hq hq' ?_,hessian_iff.mpr ?_⟩
    · intro u F hf
      simpa [symbol] using he 0 1 u 0 F _ hf hess_zero
    · intro v F hf
      simpa [symbol] using he 1 0 0 v F _ hf hess_zero
    intro H hh
    simpa only [symbol_low] using he 1 1 0 0 _ H alt_zero hh
  rintro ⟨rfl,rfl,hr⟩ a b u v F H _ hh
  rw [symbol,symbol,hessian_iff.mp hr _ hh]

end ChargeLimit.Channel
