import PairedWords.Adaptive
import PairedWords.FinalRow

/-! Histories can contain other recorded observations and discrete choices. The common part may be zero and need not be a product. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
variable {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]
variable {M ε : ℝ} {t N : ℕ} {u : ℕ → ℕ → ℝ}
open XuGap.ActualFiniteSU2OverlapU01
variable {Ω : Type}

structure GaugePath (Ω : Type) where
  sites : ℕ → ℕ
  predictor : ∀ j, Ω → Config (sites j)
  held : ∀ j, Ω → Config (sites j)
  κ : ℝ
  stiffness : 0 ≤ κ
  base : Ω → ℝ
  nonneg : ∀ w, 0 ≤ base w

variable (g : GaugePath Ω) (β γ : ℕ → ℝ)

def GaugePath.law (t : ℕ) (w : Ω) :=
  g.base w * ∏ j ∈ Finset.range t, noise (β (j+1) * g.κ) (g.predictor j w) (g.held j w)

def GaugePath.loss (j : ℕ) :=
  8 * g.κ * Fintype.card (Site (g.sites j)) * |β (j+1) - γ (j+1)|

theorem GaugePath.cost (t : ℕ) (w : Ω) :
    Likelihood (∑ j ∈ Finset.range t, g.loss β γ j) (g.law β t w) (g.law γ t w) := by
  induction t with
  | zero => simpa only [GaugePath.law,Finset.range_zero,Finset.sum_empty,Finset.prod_empty,
      mul_one] using Likelihood.refl (g.nonneg w)
  | succ j ih =>
    have h := (compare_draws g.stiffness (g.predictor j w) (β (j+1)) (γ (j+1))).ratio (g.held j w)
    simpa only [GaugePath.law,Finset.prod_range_succ,Finset.sum_range_succ,
      GaugePath.loss,mul_assoc] using ih.mul h

theorem GaugePath.compare [MeasurableSpace Ω] {ν : Measure Ω}
    (a : Density ν (g.law β t)) (b : Density ν (g.law γ t)) (h : Feedback u) (ht : t ≤ N)
    {c : ℕ → ℝ} (hc : ∀ j < t, 0 ≤ c j) (hs : ∑ j ∈ Finset.range t, c j ≤ M)
    (hl : ∀ j < t, g.loss β γ j ≤ c j * u (j+1) N) :
    DrawPair ν (g.law β t) (g.law γ t) (M * allowance t N) :=
  ⟨a,b,fun w => (g.cost β γ t w).mono (price_sum h ht hc hs hl)⟩

#print axioms PairedWords.GaugePath
#print axioms PairedWords.GaugePath.law
#print axioms PairedWords.GaugePath.loss
#print axioms PairedWords.GaugePath.cost
#print axioms PairedWords.GaugePath.compare

end PairedWords
end
