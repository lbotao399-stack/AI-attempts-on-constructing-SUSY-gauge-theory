import PairedWords.HeatApproximation
import PairedWords.Reflection

/-! A sufficient comparison of two explicit readings of the same insertions in the sharp and paired integrals. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {tr : Trajectory} {i N d : ℕ} {p q : Mark} {l : Word} {δ : ℝ}
variable {D : Notes tr}
open TwistedVacuum
variable {μ : Fin 4} {G : Set Label} {w w' : Word}
open scoped ComplexOrder
variable {k : ℕ} {W : Fin k → Word} {β u : ℝ}
variable {z : Constants}


def ComparisonTest (D : Notes tr) : Prop :=
  ∀ᶠ i in atTop, ∀ (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
    (∀ j, Strict tr i μ δ D.G (W j)) → HeatApproximation D i μ W

theorem NumberData.transfer (h : NumberData D z) (hD : Conventions D)
    (hc : ComparisonTest D) : ReflectionPositiveO D :=
  PairedWords.reflection hD (Eventually.of_forall fun _ => scalar_continuous h.scalar)
    (hc.mono fun _ hi μ δ hd k W hw =>
      heat_transfer hd hw (h.valid hw) (hi μ δ hd k W hw))

def MeanCriterion : Prop :=
  ∀ (tr : Trajectory) (D : Notes tr) (z : Constants), NumberData D z →
    (∀ (i : ℕ) (μ : Fin 4) (δ : ℝ), 0 < δ → ∀ (k : ℕ) (W : Fin k → Word),
      (∀ j, Strict tr i μ δ D.G (W j)) →
      ∀ᶠ N in atTop, ∀ β, 0 ≤ β → ∀ u, 0 ≤ u → ∀ m,
        (heatGrid D i N μ W β u m).PosSemidef) ∧
    (Conventions D → ComparisonTest D → ReflectionPositiveO D)

theorem mean_criterion : MeanCriterion :=
  fun _ _ _ h => ⟨(fun _ _ _ hd _ _ hw => h.positive hd hw),h.transfer⟩

#print axioms PairedWords.ComparisonTest
#print axioms PairedWords.NumberData.transfer
#print axioms PairedWords.MeanCriterion
#print axioms PairedWords.mean_criterion

end PairedWords
end
