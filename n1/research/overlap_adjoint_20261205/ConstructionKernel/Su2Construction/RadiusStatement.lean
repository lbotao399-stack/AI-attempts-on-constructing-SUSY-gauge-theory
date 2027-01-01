import Su2Construction.DressMap
import Su2Construction.TemporalStatement

/-! A single depth for all regulators, including all masses above the
chosen floor. Neither the coefficient norm nor the degree depends on
the number of sites. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

open Torus

structure RadiusLaw : Prop where
  words {μ : ℝ} (k : ℕ) (C : ℝ) (L : Fin k → ℝ) (hp : 0 < μ) (ht : μ ≤ 1)
      (ε : ℝ) (hε : 0 < ε) :
      ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ (r : FixedRegulator) (m : ℝ), μ ≤ m →
        ∀ (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ),
        WordBounds r c f C L →
        let P := dressed r c f overlap
        let Q := dressed r c f (partialOverlap d)
        testNorm r μ (P-Q) < ε ∧
        (∀ S : Set r.gaugeConfig, ‖testIntegral r m P S - testIntegral r m Q S‖ < ε) ∧
        (∀ z : ℂ, ‖z‖ = 1 → testNorm r μ (chart r z P - chart r z Q) < ε) ∧
        ‖timePair r m P P - timePair r m Q Q‖ < ε ∧
        |max 0 (-(timePair r m P P).re) - max 0 (-(timePair r m Q Q).re)| < ε
  polynomials {μ : ℝ} (d : ℕ) (C : ℝ)
      (hp : 0 < μ) (ht : μ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
      ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ (r : FixedRegulator) (m : ℝ), μ ≤ m →
        ∀ (P : SourcePolynomial r), finiteTest r μ P → degreeAtMost r d P →
        testNorm r μ P ≤ C →
        let X := dressSource r overlap P
        let Y := dressSource r (partialOverlap p) P
        finiteTest r μ X ∧ finiteTest r μ Y ∧
        testNorm r μ (X-Y) < ε ∧
        (∀ S : Set r.gaugeConfig, ‖testIntegral r m X S - testIntegral r m Y S‖ < ε) ∧
        (∀ z : ℂ, ‖z‖ = 1 → testNorm r μ (chart r z X - chart r z Y) < ε) ∧
        ‖timePair r m X X - timePair r m Y Y‖ < ε ∧
        |max 0 (-(timePair r m X X).re) - max 0 (-(timePair r m Y Y).re)| < ε

end XuGap.Su2Construction
end
