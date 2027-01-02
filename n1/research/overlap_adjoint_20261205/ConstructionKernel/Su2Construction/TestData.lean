import Su2Construction.Definitions
import XuGap.ExteriorEquation
import XuGap.WardGramLength

/-! The projective Euclidean source norm. A representative can be
changed off the active gauge domain. Equality on the domain is
equality in the entire exterior algebra, before Berezin evaluation. -/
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

abbrev SourcePolynomial (r : FixedRegulator) := r.gaugeConfig → Bra r.slots

variable (r : FixedRegulator)

def sameSource (P Q : SourcePolynomial r) : Prop :=
  ∀ U, gaugeDensity r.beta U ≠ 0 → P U = Q U

def insertion {k : ℕ} (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) : SourcePolynomial r :=
  fun U => c U • blade (f U)

inductive Presentation (μ : ℝ) : SourcePolynomial r → ℝ → Prop where
  | zero : Presentation μ 0 0
  | word {k : ℕ} (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
      (C : ℝ) (L : Fin k → ℝ) (hc : Measurable c) (hf : Measurable f)
      (hC : 0 ≤ C) (hL : ∀ i, 0 ≤ L i)
      (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C)
      (bf : ∀ U, gaugeDensity r.beta U ≠ 0 → ∀ i, len (f U i) ≤ L i) :
      Presentation μ (insertion r c f) (C * ∏ i, (Real.sqrt μ⁻¹ * L i))
  | add {P Q : SourcePolynomial r} {s t : ℝ} :
      Presentation μ P s → Presentation μ Q t → Presentation μ (P + Q) (s + t)
  | agree {P Q : SourcePolynomial r} {s : ℝ} :
      sameSource r P Q → Presentation μ P s → Presentation μ Q s

def finiteTest (μ : ℝ) (P : SourcePolynomial r) : Prop := ∃ s, Presentation r μ P s

def testNorm (μ : ℝ) (P : SourcePolynomial r) : ℝ := sInf {s | Presentation r μ P s}

def testDensity (m : ℝ) (P : SourcePolynomial r) (U : r.gaugeConfig) : ℂ :=
  (gaugeDensity r.beta U : ℂ) * fieldKet U m (P U)

def testIntegral (m : ℝ) (P : SourcePolynomial r) (S : Set r.gaugeConfig) : ℂ :=
  ∫ U in S, testDensity r m P U / denominator (n := r.geometry.n) r.beta m
    ∂linkMeasure r.geometry.n

end XuGap.Su2Construction
end
