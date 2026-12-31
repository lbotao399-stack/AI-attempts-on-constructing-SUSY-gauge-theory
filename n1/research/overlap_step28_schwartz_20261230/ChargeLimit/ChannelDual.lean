import ChargeLimit.ChannelTrim

/-! Cyclic averaging is self-transpose for the algebraic pairing. This will justify imposing Bianchi before testing covariance. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}
variable {E : Type} [AddCommGroup E] [Module ℂ E] {P Q : Tensor E}

variable {x : Tensor ℂ}

def rot {V : Type} (Q : Tensor V) : Tensor V := fun μ r s => Q r s μ

def applyTo (P : Tensor E) (x : Tensor ℂ) := ∑ μ, ∑ r, ∑ s, x μ r s • P μ r s

lemma rotate (P : Tensor E) (x : Tensor ℂ) :
    applyTo (rot P) (rot x) = applyTo P x := by
  simp only [applyTo,rot]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma apply_alt (P : Tensor E) (x : Tensor ℂ) :
    applyTo (alt P) x =
      (1/3:ℂ) • (applyTo P x + applyTo (rot P) x + applyTo (rot (rot P)) x) := by
  simp only [applyTo,rot,alt,← Finset.sum_add_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by module

lemma alt_apply (P : Tensor E) (x : Tensor ℂ) :
    applyTo P (alt x) =
      (1/3:ℂ) • (applyTo P x + applyTo P (rot x) + applyTo P (rot (rot x))) := by
  simp only [applyTo,rot,alt,← Finset.sum_add_distrib,Finset.smul_sum,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by module

lemma adjoint (P : Tensor E) (x : Tensor ℂ) : applyTo (alt P) x = applyTo P (alt x) := by
  have h₁ := rotate P (rot (rot x))
  have h₃ : applyTo (rot (rot P)) x = applyTo P (rot x) :=
    (rotate (rot P) (rot (rot x))).trans (rotate P (rot x))
  rw [apply_alt,alt_apply,h₃,show applyTo (rot P) x = _ from h₁,add_right_comm]

lemma apply_sub (P Q : Tensor E) (x : Tensor ℂ) :
    applyTo (P-Q) x = applyTo P x - applyTo Q x := by
  simp only [applyTo,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

lemma sub_apply (P : Tensor E) (x y : Tensor ℂ) :
    applyTo P (x-y) = applyTo P x - applyTo P y := by
  simp only [applyTo,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

lemma trim_adjoint (P : Tensor E) (x : Tensor ℂ) : applyTo (trim P) x = applyTo P (trim x) := by
  rw [trim,trim,apply_sub,sub_apply,adjoint]

end ChargeLimit.Channel
