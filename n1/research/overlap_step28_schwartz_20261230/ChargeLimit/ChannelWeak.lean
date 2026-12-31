import ChargeLimit.ChannelRotation

/-! Chirality and covariance may be available only on Bianchi fields. They hold exactly on the canonical representative. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

structure Weak (c : Bool) (A : Kernel) : Prop where
  skew : Skew A
  chiral : Equivalent (onOutput (proj c) A) A
  rotate : ∀ i j : Fin 4, i < j → Equivalent (onOutput (turn i j) A) (onInput i j A)

theorem weak_iff : Weak c A ↔ Skew A ∧ Current c (trim A) := by
  constructor
  · intro h
    refine ⟨h.skew,h.skew.trim,?_,?_⟩
    · have he := (quotient (skew_output h.skew _) h.skew).mp h.chiral
      rw [trim_output] at he
      exact fun μ r s => congrArg (fun P : Kernel => P μ r s) he
    intro i j hij
    have he := (quotient (skew_output h.skew _) (skew_input h.skew i j)).mp (h.rotate i j hij)
    rw [trim_output,trim_input] at he
    exact fun μ r s => congrArg (fun P : Kernel => P μ r s) he
  rintro ⟨hs,h⟩
  refine ⟨hs,?_,?_⟩
  · rw [quotient (skew_output hs _) hs,trim_output]
    exact funext fun μ => funext fun r => funext fun s => h.chiral μ r s
  intro i j hij
  rw [quotient (skew_output hs _) (skew_input hs _ _),trim_output,trim_input]
  exact funext fun μ => funext fun r => funext fun s => h.move i j hij μ r s

lemma weak_of_current (h : Current c A) : Weak c A := by
  refine ⟨h.skew,?_,?_⟩
  · have he : onOutput (proj c) A = A := by
      funext μ r s
      exact h.chiral μ r s
    rw [he]
    exact fun _ _ _ => rfl
  intro i j hij
  have he : onOutput (turn i j) A = onInput i j A := by
    funext μ r s
    exact h.move i j hij μ r s
  rw [he]
  exact fun _ _ _ => rfl

lemma current_trim (h : Current c A) : Current c (trim A) :=
  (weak_iff.mp (weak_of_current h)).2

end ChargeLimit.Channel
