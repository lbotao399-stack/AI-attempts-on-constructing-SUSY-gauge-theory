import Su2Construction.TestData
import Su2Construction.AxialStatement

/-! Bounded measurable tests and the original integral. Separation is on
the active gauge domain. The absolute estimate needs a positive mass
floor. The equality of functionals and integrability do not. -/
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

structure TestLaw (r : FixedRegulator) : Prop where
  word (m : ℝ) (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)
      (S : Set r.gaugeConfig) : testIntegral r m (insertion r c q.rows) S = measured r m q c S
  raw (m : ℝ) {k : ℕ} (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
      (U : r.gaugeConfig) : testDensity r m (insertion r c f) U =
        c U * ((gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U))
  integrable {μ : ℝ} {P : SourcePolynomial r} (m : ℝ) (h : finiteTest r μ P) :
      Integrable (testDensity r m P) (linkMeasure r.geometry.n)
  representative {P Q : SourcePolynomial r} (m : ℝ) (S : Set r.gaugeConfig) (h : sameSource r P Q) :
      testIntegral r m P S = testIntegral r m Q S
  linear (m : ℝ) (S : Set r.gaugeConfig) (P : SourcePolynomial r) (z : ℂ) :
      testIntegral r m (z • P) S = z * testIntegral r m P S
  sum {μ : ℝ} {P Q : SourcePolynomial r} (m : ℝ) (S : Set r.gaugeConfig) (hp : finiteTest r μ P) (hq : finiteTest r μ Q) :
      testIntegral r m (P + Q) S = testIntegral r m P S + testIntegral r m Q S
  odd (m : ℝ) (S : Set r.gaugeConfig)
      {k : ℕ} (hk : Odd k) (c : r.gaugeConfig → ℂ)
      (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
      testIntegral r m (insertion r c f) S = 0
  empty {m : ℝ} (hm : 0 ≤ m) :
      testIntegral r m 1 Set.univ = 1
  cost {μ : ℝ} {P : SourcePolynomial r} {s : ℝ} (h : Presentation r μ P s) : testNorm r μ P ≤ s
  unit {μ : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) :
      testNorm r μ 1 = 1
  zero (μ : ℝ) : testNorm r μ 0 = 0
  nonnegative (μ : ℝ) (P : SourcePolynomial r) : 0 ≤ testNorm r μ P
  separates {μ : ℝ} {P : SourcePolynomial r} (h : finiteTest r μ P) (hp : 0 < μ) (ht : μ ≤ 1) :
      testNorm r μ P = 0 ↔ sameSource r P 0
  congruent {μ : ℝ} {P Q : SourcePolynomial r} (h : sameSource r P Q) : testNorm r μ P = testNorm r μ Q
  add {μ : ℝ} {P Q : SourcePolynomial r} (h : finiteTest r μ P) (g : finiteTest r μ Q) :
      finiteTest r μ (P + Q)
  mul {μ : ℝ} {P Q : SourcePolynomial r} (h : finiteTest r μ P) (g : finiteTest r μ Q) :
      finiteTest r μ (P * Q)
  smul {μ : ℝ} {P : SourcePolynomial r} (h : finiteTest r μ P) (z : ℂ) :
      finiteTest r μ (z • P)
  triangle {μ : ℝ} {P Q : SourcePolynomial r} (h : finiteTest r μ P) (g : finiteTest r μ Q) :
      testNorm r μ (P + Q) ≤ testNorm r μ P + testNorm r μ Q
  product {μ : ℝ} {P Q : SourcePolynomial r} (h : finiteTest r μ P) (g : finiteTest r μ Q) :
      testNorm r μ (P * Q) ≤ testNorm r μ P * testNorm r μ Q
  scalar {μ : ℝ} {P : SourcePolynomial r} (h : finiteTest r μ P) (z : ℂ) :
      testNorm r μ (z • P) = ‖z‖ * testNorm r μ P
  density {μ : ℝ} {P : SourcePolynomial r} {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (U : r.gaugeConfig) (h : finiteTest r μ P) :
      ‖testDensity r m P U‖ ≤ massWeight r m U * testNorm r μ P
  variation {μ : ℝ} {P : SourcePolynomial r} {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (S : Set r.gaugeConfig) (h : finiteTest r μ P) :
      IntegrableOn (fun U => testDensity r m P U /
        denominator (n := r.geometry.n) r.beta m) S (linkMeasure r.geometry.n) ∧
      (∫ U in S, ‖testDensity r m P U / denominator (n := r.geometry.n) r.beta m‖
        ∂linkMeasure r.geometry.n) ≤ testNorm r μ P ∧
      ‖testIntegral r m P S‖ ≤ testNorm r μ P
  event {μ : ℝ} {P : SourcePolynomial r} {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (S : Set r.gaugeConfig) (h : finiteTest r μ P) :
      (∫ U in S, ‖testDensity r m P U / denominator (n := r.geometry.n) r.beta m‖
        ∂linkMeasure r.geometry.n) ≤
        (∫ U in S, massWeight r m U ∂linkMeasure r.geometry.n) / massZ r m * testNorm r μ P
  two_tests {μ : ℝ} {P Q : SourcePolynomial r} {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (S : Set r.gaugeConfig) (h : finiteTest r μ P) (g : finiteTest r μ Q) :
      ‖testIntegral r m (P * Q) S‖ ≤ testNorm r μ P * testNorm r μ Q
  fixed {μ : ℝ} {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (S : Set r.gaugeConfig) {k : ℕ} (c : r.gaugeConfig → ℂ) (f : Fin k → r.slots → ℂ)
      {C : ℝ} (hc : Measurable c) (hC : 0 ≤ C)
      (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C) :
      ‖testIntegral r m (insertion r c (fun _ => f)) S‖ ≤
        C * (Real.sqrt μ⁻¹)^k * ∏ i, len (f i)
  cell (f : r.slots → ℂ) :
      r.physicalFieldRow f =
        ((r.spacing : ℂ)^4) • (((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ)⁻¹ • f)
  length (f : r.slots → ℂ) :
      len (r.physicalFieldRow f) =
        Real.sqrt r.spacing * Real.sqrt (r.spacing ^ 4 * ∑ i, ‖f i‖ ^ 2)
  sites {μ : ℝ} {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (S : Set r.gaugeConfig) {k : ℕ} (c : r.gaugeConfig → ℂ) (x : Fin k → r.slots)
      {C : ℝ} (hc : Measurable c) (hC : 0 ≤ C)
      (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C) :
      ‖testIntegral r m (insertion r c (fun _ j =>
        ((r.spacing * Real.sqrt r.spacing : ℝ) : ℂ)⁻¹ • (Pi.single (x j) 1 : r.slots → ℂ))) S‖ ≤
        C * (Real.sqrt μ⁻¹)^k * ((r.spacing * Real.sqrt r.spacing)⁻¹)^k
  smeared {μ : ℝ} {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (S : Set r.gaugeConfig) {k : ℕ} (c : r.gaugeConfig → ℂ) (f : Fin k → r.slots → ℂ)
      {C : ℝ} (hc : Measurable c) (hC : 0 ≤ C)
      (bc : ∀ U, gaugeDensity r.beta U ≠ 0 → ‖c U‖ ≤ C) :
      ‖testIntegral r m (insertion r c (fun _ j => r.physicalFieldRow (f j))) S‖ ≤
        C * (Real.sqrt μ⁻¹)^k * ((Real.sqrt r.spacing)^k *
          ∏ j, Real.sqrt (r.spacing ^ 4 * ∑ i, ‖f j i‖ ^ 2))

end XuGap.Su2Construction
end
