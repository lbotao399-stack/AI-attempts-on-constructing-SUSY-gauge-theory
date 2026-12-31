import ChargeLimit.ChannelDual

/-! Testing on the actual alternating Bianchi subspace is equivalent to taking the quotient by cyclic coefficients. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}
variable {E : Type} [AddCommGroup E] [Module ℂ E] {P Q : Tensor E}

def spike (μ r s : Fin 4) : Tensor ℂ := fun i j k =>
  if μ = i then if r = j then if s = k then 1 else 0 else 0 else 0

lemma spike_apply (P : Tensor E) (μ r s : Fin 4) : applyTo P (spike μ r s) = P μ r s := by
  simp [applyTo,spike,ite_smul]

lemma spike_skew (μ r s : Fin 4) : Skew (spike μ r s - spike μ s r) := by
  intro i j k
  have h (r s : Fin 4) : spike μ r s i k j = spike μ s r i j k := by
    simp only [spike]
    split_ifs <;> rfl
  simp only [Pi.sub_apply,h r s,h s r,neg_sub]

def Equivalent (P Q : Tensor E) := ∀ x : Tensor ℂ, Skew x → Closed x →
  applyTo P x = applyTo Q x

theorem quotient (hp : Skew P) (hq : Skew Q) : Equivalent P Q ↔ trim P = trim Q := by
  constructor
  · intro h
    funext μ r s
    have he := h _ (spike_skew μ r s).trim (trim_closed _)
    rw [← trim_adjoint,← trim_adjoint,sub_apply,sub_apply,spike_apply,spike_apply,
      spike_apply,spike_apply,hp.trim μ r s,hq.trim μ r s,sub_neg_eq_add,
      sub_neg_eq_add,← two_smul ℂ,← two_smul ℂ] at he
    exact smul_right_injective _ (two_ne_zero' ℂ) he
  intro h x _ hx
  calc
    _ = applyTo (trim P) x := by rw [trim_adjoint,hx.trim]
    _ = _ := by rw [h,trim_adjoint,hx.trim]

theorem annihilator (hp : Skew P) (hq : Skew Q) :
    Equivalent P Q ↔ Cyclic (P-Q) := (quotient hp hq).trans trim_eq_iff

end ChargeLimit.Channel
