import PairedWords.OddGrid
import PairedWords.TwoLimits

/-! Ordered reflection positivity at fixed period, under the two explicit local history representations and their estimates. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open scoped ComplexConjugate
variable {𝒰 : Ultrafilter ℕ}
open TwistedVacuum
variable {W : Fin k → Word} {M ε c : ℝ} {t N : ℕ}

def HistoryBounds (D : Notes tr) (i : ℕ) (μ : Fin 4) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → Estimates D i μ W

theorem HistoryBounds.plane (h : HistoryBounds D i μ) : AtPeriod D i μ :=
  fun δ hd k W hw => (h δ hd k W hw).compare

theorem analytic_reflection (h : Conventions D) (hz : ∀ᶠ i in atTop, ScalarContinuous D i D.G)
    (hB : ∀ᶠ i in atTop, ∀ μ, HistoryBounds D i μ) : ReflectionPositiveO D :=
  reflection h hz (hB.mono fun _ hi μ => (hi μ).plane)

theorem exact_from_histories (h : Conventions D)
    (hB : ∀ᶠ i in atTop, ∀ μ, HistoryBounds D i μ) :
    ReflectionPositiveO (exactNotes D) :=
  recentered_reflection h (hB.mono fun _ hi μ => (hi μ).plane)

theorem averaged_from_histories {K : TableFamily tr} {r : ℕ → ℕ}
    (h : OddGrid D K r)
    (hv : Conventions (resetScalar D (sampleScalar (averaged K))))
    (hB : ∀ᶠ i in atTop, ∀ μ,
      HistoryBounds (resetScalar D (sampleScalar (aligned K r μ))) i μ) :
    ReflectionPositiveO (resetScalar D (sampleScalar (averaged K))) :=
  h.reflection hv (hB.mono fun _ hi μ => (hi μ).plane)

#print axioms PairedWords.HistoryBounds
#print axioms PairedWords.HistoryBounds.plane
#print axioms PairedWords.analytic_reflection
#print axioms PairedWords.exact_from_histories
#print axioms PairedWords.averaged_from_histories

end PairedWords
end
