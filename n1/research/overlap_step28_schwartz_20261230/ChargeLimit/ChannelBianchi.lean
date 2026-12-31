import ChargeLimit.CubeProject

/-! Alternating tensors with the first Bianchi identity. Cyclic averaging splits the part invisible to all such tests. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

abbrev Tensor (E : Type) := Fin 4 → Fin 4 → Fin 4 → E
variable {E : Type} [AddCommGroup E] [Module ℂ E] {P Q : Tensor E}

def Skew (P : Tensor E) := ∀ μ r s, P μ s r = -P μ r s

def Closed (P : Tensor E) := ∀ μ r s, P μ r s + P r s μ + P s μ r = 0

def Cyclic (P : Tensor E) := ∀ μ r s, P μ r s = P r s μ

def alt (P : Tensor E) : Tensor E := fun μ r s =>
  (1/3:ℂ) • (P μ r s + P r s μ + P s μ r)

def trim (P : Tensor E) : Tensor E := P - alt P

lemma trim_eq (P : Tensor E) (μ r s : Fin 4) :
    trim P μ r s = P μ r s - alt P μ r s := rfl

lemma alt_cyclic (P : Tensor E) : Cyclic (alt P) := by
  intro μ r s
  rw [alt,alt]
  congr 1
  abel

lemma alt_times (P : Tensor E) (μ r s : Fin 4) :
    alt P μ r s + alt P μ r s + alt P μ r s = P μ r s + P r s μ + P s μ r := by
  rw [alt]
  module

theorem trim_closed (P : Tensor E) : Closed (trim P) := by
  intro μ r s
  simp only [trim_eq]
  rw [← alt_cyclic P r,← alt_cyclic P μ,sub_add_sub_comm,sub_add_sub_comm,
    alt_times,sub_self]

lemma Skew.trim (h : Skew P) : Skew (Channel.trim P) := by
  intro μ r s
  rw [trim_eq,trim_eq,alt,alt,h μ r s,h s μ r,h r s μ]
  module

end ChargeLimit.Channel
