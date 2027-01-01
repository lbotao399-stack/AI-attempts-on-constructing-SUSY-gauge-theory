import Su2Construction.DressMap
import Su2Construction.TemporalStatement

/-! Operator error through every physical slot. Only bounded tests of
fixed degree are used for uniformity. Gauge invariance is imposed on
the polynomial before dressing. -/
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

structure DressLaw (r : FixedRegulator) : Prop where
  word {k : ℕ} (A : r.gaugeConfig → Op r.geometry.n) (c : r.gaugeConfig → ℂ)
      (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
      dressSource r A (insertion r c f) = dressed r c f A
  ordered (A : r.gaugeConfig → Op r.geometry.n) (P Q : SourcePolynomial r) :
      dressSource r A (P*Q) = dressSource r A P * dressSource r A Q
  gauge {P : SourcePolynomial r} (h : invariantSource r P) (k : ℕ) :
      invariantSource r (dressSource r overlap P) ∧
      invariantSource r (dressSource r (partialOverlap k) P)
  degree {P : SourcePolynomial r} {d : ℕ} (hd : degreeAtMost r d P) (A : r.gaugeConfig → Op r.geometry.n) :
      degreeAtMost r d (dressSource r A P)
  telescoping {k : ℕ} {c : r.gaugeConfig → ℂ} {f : r.gaugeConfig → Fin k → r.slots → ℂ} {C : ℝ} {L : Fin k → ℝ} (w : WordBounds r c f C L) (μ : ℝ) (d : ℕ) :
      Presentation r μ (dressed r c f overlap - dressed r c f (partialOverlap d))
        (C * (Real.sqrt μ⁻¹)^k * (∏ j, L j) * ((1+256*(1023/1024:ℝ)^d)^k - 1))
  contractive {μ : ℝ} {P : SourcePolynomial r} (h : finiteTest r μ P) :
      finiteTest r μ (dressSource r overlap P) ∧
      testNorm r μ (dressSource r overlap P) ≤ testNorm r μ P
  truncation {μ : ℝ} {P : SourcePolynomial r} {d : ℕ} (h : finiteTest r μ P) (hd : degreeAtMost r d P) (p : ℕ) :
      finiteTest r μ (dressSource r (partialOverlap p) P) ∧
      testNorm r μ (dressSource r overlap P - dressSource r (partialOverlap p) P) ≤
        ((1+256*(1023/1024:ℝ)^p)^d - 1) * testNorm r μ P ∧
      testNorm r μ (dressSource r (partialOverlap p) P) ≤
        (1+256*(1023/1024:ℝ)^p)^d * testNorm r μ P
  contacts {μ : ℝ} {P : SourcePolynomial r} {d : ℕ} (hp : 0 < μ) (h : finiteTest r μ P)
      (hd : degreeAtMost r d P) (p : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
      testNorm r μ (chart r z (dressSource r overlap P) -
        chart r z (dressSource r (partialOverlap p) P)) ≤
      contactCost μ d * (((1+256*(1023/1024:ℝ)^p)^d - 1) * testNorm r μ P)
  integral {μ : ℝ} {m : ℝ} {P Q : SourcePolynomial r} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (S : Set r.gaugeConfig) (h : finiteTest r μ P) (g : finiteTest r μ Q) :
      ‖testIntegral r m P S - testIntegral r m Q S‖ ≤ testNorm r μ (P-Q)
  pair {μ : ℝ} {m : ℝ} {P Q : SourcePolynomial r} {X Y : SourcePolynomial r} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (h : finiteTest r μ P) (g : finiteTest r μ Q)
      (u : finiteTest r μ X) (v : finiteTest r μ Y) :
      ‖timePair r m P Q - timePair r m X Y‖ ≤
        testNorm r μ (P-X) * testNorm r μ Q + testNorm r μ X * testNorm r μ (Q-Y)
  negative {μ : ℝ} {m : ℝ} {P Q : SourcePolynomial r} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (h : finiteTest r μ P) (g : finiteTest r μ Q) :
      |max 0 (-(timePair r m P P).re) - max 0 (-(timePair r m Q Q).re)| ≤
        testNorm r μ (P-Q) * (testNorm r μ P + testNorm r μ Q)

end XuGap.Su2Construction
end
