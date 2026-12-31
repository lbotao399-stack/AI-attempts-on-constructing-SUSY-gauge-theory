import ChargeLimit.ChannelHessian

/-! A decomposable first derivative and an alternating field suffice to determine each of the other two tensors. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

abbrev Covector := Fin 4 → ℂ
abbrev Form := Fin 4 → Fin 4 → ℂ

def Alternates (F : Form) := ∀ r s, F s r = - F r s
def tensor (u : Covector) (F : Form) : Tensor ℂ := fun μ r s => u μ * F r s
def e (i : Fin 4) : Covector := fun j => if i = j then 1 else 0
def face (r s : Fin 4) : Form := fun i j => e r i * e s j - e s i * e r j

lemma face_alt (r s : Fin 4) : Alternates (face r s) := by
  intro i j
  simp only [face]
  ring

lemma tensor_face (μ r s : Fin 4) :
    tensor (e μ) (face r s) = spike μ r s - spike μ s r := by
  funext i j k
  simp only [tensor,e,face,Pi.sub_apply,spike]
  split_ifs <;> norm_num

lemma probe (h : Skew A) (μ r s : Fin 4) :
    applyTo A (tensor (e μ) (face r s)) = (2:ℂ) • A μ r s := by
  rw [tensor_face,sub_apply,spike_apply,spike_apply,h μ r s,sub_neg_eq_add,two_smul]

theorem ext_tensor (h : Skew A) (g : Skew B)
    (ht : ∀ u F, Alternates F → applyTo A (tensor u F) = applyTo B (tensor u F)) : A = B := by
  funext μ r s
  have he := ht (e μ) _ (face_alt r s)
  rw [probe h,probe g] at he
  exact smul_right_injective _ (two_ne_zero' ℂ) he

end ChargeLimit.Channel
