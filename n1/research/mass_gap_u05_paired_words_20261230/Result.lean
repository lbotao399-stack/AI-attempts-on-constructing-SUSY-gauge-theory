import PairedWords.ReflectionTarget
import PairedWords.MeanCriterion
import PairedWords.CutSupport
import PairedWords.Nonzero

/-! Finite ordered reflection, change of link law and conditional transfer to the original reflection predicate. -/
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

open scoped Matrix Matrix.L2OpNorm ComplexOrder

def Microscopic : Prop :=
  ∀ (n : ℕ) [NeZero n] (h : EvenBox n) (a : Fin 4) (k : ℕ)
    (E : Experiment n a (Fin k)),
    Gram E.numerator ∧ E.numerator.PosSemidef ∧
    (E.vacuum ≠ 0 → Gram E.normalized) ∧
    ∀ x y, letI := E.finite
           E.numerator x y = highIntegral h E.full (E.read x) (E.read y) E.β E.u E.m

theorem finite_bound : Microscopic := by
  intro n _ h a k E
  exact ⟨E.positive h,E.psd h,E.normalized_gram h,high_entry h E⟩

def Claim : Prop :=
  Microscopic ∧ MeanCriterion ∧
  (∀ (n : ℕ) [NeZero n] (a : Fin 4) (b : Bool) (x : Lower n a) (j : Fin 4),
    Supported b (triple x j) ∧ ∀ U : Config n,
      ordered (bitFermions occupation) b (triple x j) U ≠ 0) ∧
  (∀ (n : ℕ) (κ : ℝ), 0 ≤ κ → ∀ (Q : Config n) (β γ : ℝ),
    ∫ U, |noise (β*κ) Q U - noise (γ*κ) Q U| ∂linkMeasure n ≤
      8 * κ * Fintype.card (Site n) * |β-γ|) ∧
  (∀ (tr : Trajectory) (D : Notes tr), Conventions D →
    (∀ᶠ i in atTop, ScalarContinuous D i D.G) →
    (∀ᶠ i in atTop, ∀ μ, HistoryBounds D i μ) → ReflectionPositiveO D) ∧
  (∀ (tr : Trajectory) (D : Notes tr), Conventions D →
    (∀ᶠ i in atTop, ∀ μ, HistoryBounds D i μ) → ReflectionPositiveO (exactNotes D)) ∧
  (∀ (tr : Trajectory) (D : Notes tr) (K : TableFamily tr) (r : ℕ → ℕ), OddGrid D K r →
    Conventions (resetScalar D (sampleScalar (averaged K))) →
    (∀ᶠ i in atTop, ∀ μ, HistoryBounds (resetScalar D (sampleScalar (aligned K r μ))) i μ) →
    ReflectionPositiveO (resetScalar D (sampleScalar (averaged K))))

theorem verified : Claim :=
  ⟨finite_bound,mean_criterion,(fun _ _ _ b x j => ⟨triple_supported b x j,triple_nonzero (bit_filled _) b x j⟩),
    (fun _ _ => noise_variation),(fun _ _ => analytic_reflection),
    (fun _ _ => exact_from_histories),fun _ _ _ _ => averaged_from_histories⟩

#print axioms PairedWords.Microscopic
#print axioms PairedWords.finite_bound
#print axioms PairedWords.Claim
#print axioms PairedWords.verified

end PairedWords
end
