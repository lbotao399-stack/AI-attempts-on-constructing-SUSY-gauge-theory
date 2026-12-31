import ChargeLimit.ChannelBianchi

/-! A linear splitting of alternating tensors, independent of the spin representation. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}
variable {E : Type} [AddCommGroup E] [Module ℂ E] {P Q : Tensor E}

lemma Closed.trim (h : Closed P) : Channel.trim P = P := by
  funext μ r s
  rw [trim_eq,alt,h,smul_zero,sub_zero]

lemma Cyclic.trim (h : Cyclic P) : Channel.trim P = 0 := by
  funext μ r s
  rw [trim_eq,alt,← h r s μ,← h μ r s]
  change _ = (0:E)
  module

lemma trim_sub (P Q : Tensor E) : trim (P-Q) = trim P - trim Q := by
  funext μ r s
  simp only [trim_eq,Pi.sub_apply,alt]
  module

lemma trim_add (P Q : Tensor E) : trim (P+Q) = trim P + trim Q := by
  funext μ r s
  simp only [trim_eq,Pi.add_apply,alt]
  module

lemma trim_scale (P : Tensor E) (z : ℂ) : trim (z • P) = z • trim P := by
  funext μ r s
  simp only [trim_eq,Pi.smul_apply,alt]
  module

lemma trim_idem (P : Tensor E) : trim (trim P) = trim P := (trim_closed _).trim

theorem trim_eq_iff : trim P = trim Q ↔ Cyclic (P-Q) := by
  rw [← sub_eq_zero,← trim_sub]
  constructor
  · intro h
    rw [trim,sub_eq_zero] at h
    exact h.symm ▸ alt_cyclic _
  exact Cyclic.trim

end ChargeLimit.Channel
