import ChargeLimit.ChannelCubic

/-! The only surviving patterns are permutations of the output and a complementary pair. This is a Boolean calculation on four spin labels. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {U : Triple} {k : Fin 4}

def Fits (α i j k : Fin 4) :=
  (α = i ∧ peer j = k) ∨ (α = j ∧ peer i = k) ∨ (α = k ∧ peer i = j)

lemma patterns : ∀ α i j k : Fin 4,
    Two (ea α) (ea i) (ea j) (ea k) → Two (we α) (we i) (we j) (we k) →
      Fits α i j k := by
  unfold Two Fits
  decide

lemma Cubic.fits (h : Cubic U) (hu : U α i j k ≠ 0) : Fits α i j k := by
  have he := h.move 0 1 (by decide) α i j k
  have hw := h.move 2 3 (by decide) α i j k
  rw [diagonal_east] at he
  rw [diagonal_west] at hw
  exact patterns _ _ _ _ (diagonal_test ea he hu) (diagonal_test we hw hu)

lemma Cubic.vanish (h : Cubic U) (hn : ¬ Fits α i j k) : U α i j k = 0 :=
  Classical.byContradiction fun hu => hn (h.fits hu)

lemma peer_twice (i : Fin 4) : peer (peer i) = i := by fin_cases i <;> rfl
lemma peer_ne (i : Fin 4) : peer i ≠ i := by fin_cases i <;> decide

lemma peer_injective : Function.Injective peer :=
  Function.Involutive.injective peer_twice

lemma Cubic.diagonal (h : Cubic U) (hn : peer i ≠ j) (β : Fin 4) :
    U β i j j = 0 := by
  exact h.vanish (by simp [Fits,hn,peer_ne])

theorem Cubic.ext (h : Cubic U) (hk : ∀ α j, U α α j (peer j) = 0) :
    U = 0 := by
  funext α i j k
  change U α i j k = 0
  by_contra hn
  rcases h.fits hn with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hn (hk _ _)
  · rw [h.swap₁] at hn
    exact hn (hk _ _)
  rw [h.swap₂,h.swap₁] at hn
  exact hn (hk _ _)

end ChargeLimit.Channel
