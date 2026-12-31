import ChargeLimit.ChannelCanonical
import ChargeLimit.ChannelLowSpace
import ChargeLimit.ChannelColored
import ChargeLimit.ChannelSinglet

/-! The Bianchi summand and the space of three independent tensor slots. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def closedSpace (c : Bool) := Submodule.span ℂ ({force c} : Set Kernel)

lemma scalar_closed (c : Bool) (z : ℂ) : Closed (z • force c) := by
  have ht := trim_closed (z • force c)
  rwa [trim_scale,(force_closed c).trim] at ht

lemma scalar_current (c : Bool) (z : ℂ) : Current c (z • force c) :=
  (space c).smul_mem z (force_current c)

theorem closed_iff : A ∈ closedSpace c ↔ Current c A ∧ Closed A := by
  rw [closedSpace,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨scalar_current c _,scalar_closed c _⟩
  exact fun h => ⟨_,(canonical h.1 h.2).symm⟩

theorem closed_dim (c : Bool) : Module.finrank ℂ (closedSpace c) = 1 :=
  finrank_span_singleton (force_ne c)

abbrev Jet (c : Bool) := space c × space c × closedSpace c

theorem jet_dim (c : Bool) : Module.finrank ℂ (Jet c) = 5 := by
  rw [Module.finrank_prod,Module.finrank_prod,dimension,closed_dim]

def fstCoeff (c : Bool) (A : Kernel) := 2 * (left c A + right c A)
def sndCoeff (c : Bool) (A : Kernel) := 4 * right c A

lemma current_expand (h : Current c A) :
    combine c (fstCoeff c A) (sndCoeff c A) = A := by
  rw [fstCoeff,sndCoeff,← inverse,h.classify]

lemma fst_combine (c : Bool) (x y : ℂ) : fstCoeff c (combine c x y) = x := by
  rw [fstCoeff,convert,left_combo,right_combo]
  ring

lemma snd_combine (c : Bool) (x y : ℂ) : sndCoeff c (combine c x y) = y := by
  rw [sndCoeff,convert,right_combo]
  ring

end ChargeLimit.Channel
