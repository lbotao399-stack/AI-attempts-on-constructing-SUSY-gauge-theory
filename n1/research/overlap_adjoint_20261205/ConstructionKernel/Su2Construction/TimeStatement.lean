import Su2Construction.TimeData
import Su2Construction.InvariantData

/-! Reflection through the time link on the full signed torus.
The last inequality bounds a possible defect. It makes no assertion
that the defect vanishes. -/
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

open Torus SeaRoots

structure TimeLaw (r : FixedRegulator) : Prop where
  site {n : ℕ} [NeZero n] (s : ℤ) (x : Site n) :
      (timeMove s).site x = (x.1,x.2.1,x.2.2.1,x.2.2.2 + cls n s)
  sign {n : ℕ} [NeZero n] (s : ℤ) (x : Site n) :
      (timeMove s).sgn x = turnSign n s (coord x 3)
  spin {n : ℕ} [NeZero n] (v : Test (Slot n)) (i : Slot n) :
      mirrorRow n v (mirrorSlot i) = star (v i) * mirrorSign i
  link {n : ℕ} [NeZero n] (U : Config n) (x : Site n) (d : Fin 4) :
      reflectedLinks U (x,d) =
        if d = 3 then (U (rsite 3 x,3))⁻¹ else U (advance (rsite 3 x) 3,d)
  shift_word {k : ℕ} (τ : Move r.geometry.n) (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
      moveSource r τ (insertion r c f) =
        insertion r (c ∘ τ.cfg) (fun U j => τ.row (f (τ.cfg U) j))
  reflect_word {k : ℕ} (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
      reflected r (insertion r c f) =
        insertion r (fun U => star (c (reflectedLinks U)))
          (fun U j => reflectedRow r.geometry.n (f (reflectedLinks U) j.rev))
  period {k : ℕ} (c : r.gaugeConfig → ℂ)
      (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
      timeShift r (r.geometry.n:ℤ) (insertion r c f) = ((-1:ℂ)^k) • insertion r c f
  translate (s t : ℤ) (P : SourcePolynomial r) :
      timeShift r s (timeShift r t P) = timeShift r (s+t) P
  identity (P : SourcePolynomial r) : timeShift r 0 P = P
  reverse (P Q : SourcePolynomial r) :
      reflected r (P*Q) = reflected r Q * reflected r P
  antilinear (z : ℂ) (P : SourcePolynomial r) :
      reflected r (z • P) = star z • reflected r P
  additive (P Q : SourcePolynomial r) :
      reflected r (P+Q) = reflected r P + reflected r Q
  involution (P : SourcePolynomial r) :
      reflected r (reflected r P) = P
  intertwine (s : ℤ) (P : SourcePolynomial r) :
      reflected r (timeShift r s P) = timeShift r (-s) (reflected r P)
  shift_finite (s : ℤ) (P : SourcePolynomial r) (μ : ℝ) :
      finiteTest r μ (timeShift r s P) ↔ finiteTest r μ P
  shift_norm (s : ℤ) (P : SourcePolynomial r) (μ : ℝ) :
      testNorm r μ (timeShift r s P) = testNorm r μ P
  reflect_finite {μ : ℝ} {P : SourcePolynomial r} (h : finiteTest r μ P) : finiteTest r μ (reflected r P)
  reflect_norm (P : SourcePolynomial r) (μ : ℝ) :
      testNorm r μ (reflected r P) = testNorm r μ P
  translated (m : ℝ) (τ : Move r.geometry.n) (P : SourcePolynomial r) :
      testIntegral r m (moveSource r τ P) Set.univ = testIntegral r m P Set.univ
  conjugate (m : ℝ) (P : SourcePolynomial r) :
      testIntegral r m (reflected r P) Set.univ = star (testIntegral r m P Set.univ)
  gauge_sum {P Q : SourcePolynomial r} (h : invariantSource r P) (a : invariantSource r Q) :
      invariantSource r (P+Q)
  gauge_product {P Q : SourcePolynomial r} (h : invariantSource r P) (a : invariantSource r Q) :
      invariantSource r (P*Q)
  gauge_scalar {P : SourcePolynomial r} (h : invariantSource r P) (z : ℂ) :
      invariantSource r (z • P)
  gauge_translate {P : SourcePolynomial r} (h : invariantSource r P) (τ : Move r.geometry.n) :
      invariantSource r (moveSource r τ P)
  gauge_reflect {P : SourcePolynomial r} (h : invariantSource r P) :
      invariantSource r (reflected r P)
  gauge_density {P : SourcePolynomial r} (m : ℝ) (h : invariantSource r P)
      (g : Frames r.geometry.n) (U : r.gaugeConfig) :
      testDensity r m P (SeaRoots.gauge g U) = testDensity r m P U
  adjoint (m : ℝ) (P Q : SourcePolynomial r) :
      timePair r m P Q = star (timePair r m Q P)
  real_diagonal (m : ℝ) (P : SourcePolynomial r) :
      (timePair r m P P).im = 0
  pair_scalar (m : ℝ) (P Q : SourcePolynomial r) (z w : ℂ) :
      timePair r m (z • P) (w • Q) = star z * w * timePair r m P Q
  pair_sum {μ : ℝ} {m : ℝ} {P Q V W : SourcePolynomial r}
      (h : finiteTest r μ P) (g : finiteTest r μ Q) (a : finiteTest r μ V) (b : finiteTest r μ W) :
      timePair r m (P+Q) (V+W) = (timePair r m P V + timePair r m P W) +
        (timePair r m Q V + timePair r m Q W)
  bound {μ : ℝ} {m : ℝ} {P Q : SourcePolynomial r} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (h : finiteTest r μ P) (g : finiteTest r μ Q) :
      ‖timePair r m P Q‖ ≤ testNorm r μ P * testNorm r μ Q
  defect {μ : ℝ} {m : ℝ} {P : SourcePolynomial r} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (h : finiteTest r μ P) :
      0 ≤ max 0 (-(timePair r m P P).re) ∧
        max 0 (-(timePair r m P P).re) ≤ testNorm r μ P ^ 2

end XuGap.Su2Construction
end
