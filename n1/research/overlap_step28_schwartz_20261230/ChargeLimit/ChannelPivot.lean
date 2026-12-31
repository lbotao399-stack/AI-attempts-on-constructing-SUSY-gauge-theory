import ChargeLimit.ChannelMatrices

/-! Actual centered product tests for the classical Dirac and Maxwell rows. Each identity determines a unique reading. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {F : Form} {H : Tensor ℂ} {t : ℂ}

lemma zero_apply (x : Tensor ℂ) : applyTo (0 : Kernel) x = 0 := by simp [applyTo]

theorem dirac (c : Bool) (ht : t ≠ 0) (a b : ℂ) (u v : Covector)
    (hf : Alternates F) (hh : Hessian H) :
    bare t c fermion (affine a u) (affine b v) (potential F H) =
    a • (proj c * gammaForm F * slash v) := by
  rw [← fermion_read c ht a b u v F H hf hh,realize ht _ _ _ _ _ _ _ hf hh,symbol,
    zero_apply,zero_apply,fermion_matrix c hf,smul_zero,smul_zero,zero_add,add_zero]

theorem maxwell (c : Bool) (ht : t ≠ 0) (a b : ℂ) (u v : Covector)
    (hf : Alternates F) (hh : Hessian H) :
    bare t c gauge (affine a u) (affine b v) (potential F H) =
    (a*b) • (proj c * slash (divergence (curl H))) := by
  rw [← gauge_read c ht a b u v F H hf hh,realize ht _ _ _ _ _ _ _ hf hh,symbol,
    zero_apply,zero_apply,gauge_matrix c (skew_curl H),smul_zero,smul_zero,zero_add,zero_add]

theorem bare_injective (c : Bool) (ht : t ≠ 0) {p q : Read}
    (he : ∀ a b u v F H, Alternates F → Hessian H →
      bare t c p (affine a u) (affine b v) (potential F H) =
      bare t c q (affine a u) (affine b v) (potential F H)) : p = q := by
  have h₁ := combine_current c (p 0) (p 1)
  have h₂ := combine_current c (p 2) (p 3)
  have h₃ := weak_of_current (curvature_current c p)
  have hull := fun r => (hasReadings_iff ht h₁ h₂ h₃ r).trans (matches_iff h₁ h₂ h₃ r)
  have hp : HasReadings c (combine c (p 0) (p 1)) (combine c (p 2) (p 3))
      (curvaturePart c p) t p := by
    intro a b u v F H hf hh
    rw [realize ht _ _ _ _ _ _ _ hf hh,bare_eval ht _ _ _ _ _ _ hf hh]
  exact (readings c).injective (((hull p).mp hp).trans ((hull q).mp
    (fun a b u v F H hf hh => (hp a b u v F H hf hh).trans (he a b u v F H hf hh))).symm)

end ChargeLimit.Channel
