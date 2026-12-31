import ChargeLimit.ChannelPolynomial

/-! Quadratic gauge potentials prescribe curvature and its derivative independently, using actual centered differences. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

abbrev Potential := Fin 4 → Covector → ℂ

def potential (F : Form) (H : Tensor ℂ) : Potential := fun s x =>
  (affine 0 (fun r => F r s) x + bil (fun i j => H i j s) x x) / 2

variable {t : ℂ} {H : Tensor ℂ} {F : Form}

lemma diff_potential (ht : t ≠ 0) (hh : Hessian H) (F : Form) (x : Covector) (r s : Fin 4) :
    diff t (potential F H s) x r = affine (F r s / 2) (fun i => H r i s) x := by
  have he := (div_eq_iff (mul_ne_zero (two_ne_zero' ℂ) ht)).mp
    (diff_affine ht 0 (fun i => F i s) x r)
  have hb := bil_difference (fun i j => H i j s) x (t • e r)
  rw [bil_flip _ (fun i j => hh i j s) x,bil_axis] at hb
  rw [diff,div_eq_iff (mul_ne_zero (two_ne_zero' ℂ) ht)]
  unfold potential
  conv_rhs => lhs; unfold affine
  linear_combination he / 2 + hb / 2

def field (t : ℂ) (A : Potential) (x : Covector) : Form :=
  fun r s => diff t (A s) x r - diff t (A r) x s

def second (t : ℂ) (A : Potential) : Tensor ℂ := fun μ r s =>
  diff t (fun x => diff t (A s) x r) 0 μ

theorem field_zero (ht : t ≠ 0) (hf : Alternates F) (hh : Hessian H) :
    field t (potential F H) 0 = F := by
  funext r s
  rw [field,diff_potential ht hh,diff_potential ht hh,affine_zero,affine_zero,hf r s]
  ring

theorem second_zero (ht : t ≠ 0) (hh : Hessian H) (F : Form) :
    second t (potential F H) = H := by
  funext μ r s
  simp only [second,diff_potential ht hh]
  exact (diff_affine ht _ _ _ _).trans (hh r μ s)

end ChargeLimit.Channel
