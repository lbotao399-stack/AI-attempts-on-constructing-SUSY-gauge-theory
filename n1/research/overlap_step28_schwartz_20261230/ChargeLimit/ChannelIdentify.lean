import ChargeLimit.ChannelBare

/-! The five coefficients are exactly what the affine and quadratic field tests see on the divergence stencils. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def HasReadings (c : Bool) (P Q R : Kernel) (t : ℂ) (r : Read) : Prop :=
  ∀ a b u v F H, Alternates F → Hessian H →
    measured t P Q R (affine a u) (affine b v) (potential F H) =
    bare t c r (affine a u) (affine b v) (potential F H)

variable {t : ℂ} {P Q R : Kernel}

theorem hasReadings_iff (ht : t ≠ 0) (hp : Current c P) (hq : Current c Q) (hr : Weak c R)
    (r : Read) : HasReadings c P Q R t r ↔ matchesJet c P Q R r := by
  rw [← stencil_iff ht hp hq hr,stencil,measurement_iff ht]
  constructor
  · intro h a b u v F H hf hh
    have he := h a b u v F H hf hh
    rwa [realize ht _ _ _ _ _ _ _ hf hh,bare_eval ht _ _ _ _ _ _ hf hh] at he
  intro h a b u v F H hf hh
  rw [realize ht _ _ _ _ _ _ _ hf hh,bare_eval ht _ _ _ _ _ _ hf hh]
  exact h _ _ _ _ _ _ hf hh

theorem unique_bare (hp : Current c P) (hq : Current c Q) (hr : Weak c R) :
    ∃! r : Read, ∀ t : ℂ, t ≠ 0 → HasReadings c P Q R t r := by
  obtain ⟨r,h,hu⟩ := unique_readings hp hq hr
  refine ⟨r,fun _ ht => (hasReadings_iff ht hp hq hr r).mpr h,fun u he => hu u ?_⟩
  exact (hasReadings_iff one_ne_zero hp hq hr u).mp (he 1 one_ne_zero)

end ChargeLimit.Channel
