import ChargeLimit.ChannelMix

/-! No symmetric trilinear spinor coefficient survives the three tested turns. No charge assumption is needed. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {U : Triple}

lemma Cubic.self (h : Cubic U) (α : Fin 4) : U α α α (peer α) = 0 := by
  have he := h.zero_mix (peer_ne α) α
  have hz : U α α (peer α) (peer α) = 0 :=
    h.vanish (by simp [Fits,peer_ne,Ne.symm (peer_ne α)])
  have h₁ := h.swap₂ α α (peer α) α
  have h₂ := (h.swap₁ α (peer α) α α).trans h₁
  have h₃ := (h.swap₁ α (peer α) α (peer α)).trans hz
  have h₄ := (h.swap₂ α (peer α) (peer α) α).trans h₃
  rw [mix_eq,h.diagonal (peer_ne α),h.diagonal (peer_ne (peer α)),h₁,h₂,h₃,h₄,hz] at he
  apply (mul_eq_zero.mp (show (3:ℂ) * orient02 α * U α α α (peer α) = 0 from
    by linear_combination he)).resolve_left
  exact mul_ne_zero (by norm_num) (orient_ne α)

lemma Cubic.mixed (h : Cubic U) (ha : α ≠ j) (hb : peer α ≠ j) :
    U α α j (peer j) = 0 := by
  have he := h.zero_mix hb α
  have hn : α ≠ peer j := fun e => hb (by rw [e,peer_twice])
  have hm (k l : Fin 4) (hk : α ≠ k) (hl : α ≠ l) :
      U α (peer α) k l = 0 :=
    h.vanish (by simp [Fits,hk,hl,Ne.symm (peer_ne α)])
  have hz := h.diagonal (i:=α) (j:=peer j) (peer_injective.ne ha) α
  rw [mix_eq,h.diagonal hb,h.swap₂ α α (peer j) j,hz,
    hm j j ha ha,hm j (peer j) ha hn,hm (peer j) j hn ha,hm (peer j) (peer j) hn hn] at he
  apply (mul_eq_zero.mp (show (2:ℂ) * orient02 j * U α α j (peer j) = 0 from
    by linear_combination he)).resolve_left
  exact mul_ne_zero (by norm_num) (orient_ne j)

theorem cubic_zero (h : Cubic U) : U = 0 := by
  refine h.ext fun a b => ?_
  by_cases ha : a = b
  · subst b; exact h.self _
  by_cases hb : peer a = b
  · subst b; rw [peer_twice,h.swap₂,h.self]
  exact h.mixed ha hb

end ChargeLimit.Channel
