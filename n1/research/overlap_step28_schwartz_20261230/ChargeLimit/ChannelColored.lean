import ChargeLimit.ChannelAlternating

/-! No SU(2) singlet alternating spin-color cubic transforms as a spinor. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Channel.Color
variable {i j k a b c : C}

abbrev Colored := C → C → C → Triple

structure Admissible (U : Colored) : Prop where
  invariant : ∀ α i j k, Invariant₃ (fun a b c => U a b c α i j k)
  swap₁ : ∀ a b c α i j k, U a b c α i j k = -U b a c α j i k
  swap₂ : ∀ a b c α i j k, U a b c α i j k = -U a c b α i k j
  move : ∀ a b c, ∀ r s : Fin 4, r < s → ∀ α i j k,
    rotateTriple (Cube.turn r s) (U a b c) α i j k =
      2 * ∑ t, Cube.turn r s α t * U a b c t i j k

variable {U : Colored}

theorem Admissible.symmetric (h : Admissible U) (a b c : C) : Cubic (U a b c) := by
  refine ⟨fun α i j k => ?_,fun α i j k => ?_,h.move a b c⟩
  · exact (h.swap₁ a b c α i j k).trans ((h.invariant α j i k).swap₁ a b c).symm
  · exact (h.swap₂ a b c α i j k).trans ((h.invariant α i k j).swap₂ a b c).symm

theorem colored_zero (h : Admissible U) : U = 0 := by
  funext a b c
  exact cubic_zero (h.symmetric a b c)

end ChargeLimit.Channel.Color
