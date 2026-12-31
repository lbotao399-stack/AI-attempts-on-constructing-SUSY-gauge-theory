import ChargeLimit.FreeGramSplit
import ChargeLimit.FreeGramThreshold
import ChargeLimit.FreeGramPorts
import ChargeLimit.FreeGramControl

/-! The same fixed profile and partner can be used for every deletion split of the source. No signed positivity hypothesis or division by a bare matrix element is made. -/
noncomputable section
open Paper Matrix Filter MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.FreeGram
open Cube Tubes Ordered Physical Coordinates

variable {F : Flow} {g : Test} {α : Fin 4} {δ ε κ C K : ℝ}
variable {x : Stage} {D : Data} {s : ℝ} {z : ℂ}

variable {B R : Mark F} {y : Stage → ℂ}

def Separated (g : Test) (α : Fin 4) (ε : ℝ) (B R : Mark F) :=
  ∀ᶠ i in atTop, ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
    ‖readMark g α B (i,j)‖ + ‖readMark g α R (i,j)‖ ≤ K * (F.M (i,j)) ^ (-1+2*ε)

theorem Split.sources (h : Split g α y B R) (hs : Separated g α ε B R) :
    Sources F g α ε y (-readMark g α B) (-readMark g α R) := by
  refine ⟨h.scalar,?_⟩
  simpa only [Pi.neg_apply,norm_neg] using! hs

theorem calibrated {r : ℕ → ℝ} {u : ℕ → ℂ}
    (hg : Near g (1/24)) (hc : Columns F δ)
    (ht : Matched F D g α r u) (hs : 0 < s) :
    ∃ t, 0 < t ∧ t < s ∧ Free.Probe (dilate t g) ∧
      TimeOrdered (packetTest (slots (dilate t g))) ∧
      Growth F (dilate t g) α δ ∧
      ∀ (y : Stage → ℂ) (B R : Mark F) (ε : ℝ),
        Split (dilate t g) α y B R → Separated (dilate t g) α ε B R → Decay F δ ε y := by
  obtain ⟨t,h₁,h₂,hg',ho,_,hr⟩ := ht.fixed hg hc hs
  exact ⟨t,h₁,h₂,hg',ho,hr,fun _ _ _ _ h h' =>
    hr.eliminate hc.valid (h.sources h')⟩

end ChargeLimit.FreeGram
