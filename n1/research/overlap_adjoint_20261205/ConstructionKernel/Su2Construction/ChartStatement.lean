import Su2Construction.DegreeData
import Su2Construction.TimeData
import Su2Construction.InvariantData

/-! Arbitrary-degree contact expansion, transported product and
reflection. The inverse map inserts the entire exterior polynomial. -/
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

structure ChartLaw (r : FixedRegulator) : Prop where
  form {n : ℕ} (u v : Test (Slot n)) :
      contactForm n u v = (u ᵥ* (-charge⁻¹)) ⬝ᵥ v
  site {n : ℕ} (i j : Slot n) :
      contactForm n (Pi.single i 1) (Pi.single j 1) =
        if i.1 = j.1 ∧ i.2.2 = j.2.2 then chargeSpin i.2.1 j.2.1 else 0
  field {n : ℕ} [NeZero n] (u v : Test (Slot n)) (U : Config n) (e : Even n) {β : ℝ} (h : gaugeDensity β U ≠ 0) :
      fieldWord U 1 2 ![u,v] = contactForm n u v
  length {n : ℕ} [NeZero n] (u v : Test (Slot n)) (e : Even n) :
      ‖contactForm n u v‖ ≤ len u * len v
  transport {n : ℕ} [NeZero n] (u v : Test (Slot n)) (e : Even n) (τ : Move n) :
      contactForm n (τ.row u) (τ.row v) = contactForm n u v
  conjugate {n : ℕ} [NeZero n] (u v : Test (Slot n)) (e : Even n) :
      contactForm n (reflectedRow n v) (reflectedRow n u) = star (contactForm n u v)
  gauge (g : Frames r.geometry.n) (u v : Test r.slots) :
      contactForm r.geometry.n (gaugeRow g u) (gaugeRow g v) = contactForm r.geometry.n u v
  expansion {k : ℕ} (z : ℂ) (c : r.gaugeConfig → ℂ)
      (f : r.gaugeConfig → Fin (k+2) → r.slots → ℂ) :
      chart r z (insertion r c f) =
        (fun U => gen (f U 0)) *
          chart r z (insertion r c (fun U (i : Fin (k+1)) => f U i.succ)) -
        z • ∑ j : Fin (k+1), chart r z (insertion r
          (fun U => c U * ((-1:ℂ)^j.val * contactForm r.geometry.n (f U 0) (f U j.succ)))
          (fun U i => f U (j.succAbove i).succ))
  inverse (P : SourcePolynomial r) (z : ℂ) : chart r (-z) (chart r z P) = P
  forward (P : SourcePolynomial r) : chart r 1 (chart r (-1) P) = P
  faithful (z : ℂ) : Function.Injective (chart r z)
  read (P Q : SourcePolynomial r) : chart r 1 (composeChart r P Q) = chart r 1 P * chart r 1 Q
  insert (P Q : SourcePolynomial r) : composeChart r (chart r (-1) P) (chart r (-1) Q) =
      chart r (-1) (P*Q)
  associate (P Q R : SourcePolynomial r) :
      composeChart r (composeChart r P Q) R = composeChart r P (composeChart r Q R)
  pair (u v : SourceRow r) (U : r.gaugeConfig) :
      composeChart r (fun V => gen (u V)) (fun V => gen (v V)) U =
        gen (u U) * gen (v U) + contactForm r.geometry.n (u U) (v U) • (1 : Bra r.slots)
  move (z : ℂ) (τ : Move r.geometry.n) (P : SourcePolynomial r) :
      moveSource r τ (chart r z P) = chart r z (moveSource r τ P)
  reflect (z : ℂ) (P : SourcePolynomial r) :
      reflected r (chart r z P) = chart r (star z) (reflected r P)
  translate_product (P Q : SourcePolynomial r) (τ : Move r.geometry.n) :
      moveSource r τ (composeChart r P Q) = composeChart r (moveSource r τ P) (moveSource r τ Q)
  reflect_product (P Q : SourcePolynomial r) :
      reflected r (composeChart r P Q) = composeChart r (reflected r Q) (reflected r P)
  invariant_chart {P : SourcePolynomial r} (h : invariantSource r P) (z : ℂ) :
      invariantSource r (chart r z P)
  invariant_product {P Q : SourcePolynomial r} (h : invariantSource r P) (a : invariantSource r Q) :
      invariantSource r (composeChart r P Q)
  evaluate (P Q : SourcePolynomial r) (m : ℝ) (S : Set r.gaugeConfig) :
      testIntegral r m (chart r 1 (composeChart r (chart r (-1) P) (chart r (-1) Q))) S =
        testIntegral r m (P * Q) S
  pairing (P Q : SourcePolynomial r) (m : ℝ) :
      testIntegral r m (chart r 1 (composeChart r (reflected r (chart r (-1) P))
        (chart r (-1) Q))) Set.univ = timePair r m P Q
  norm {μ : ℝ} {P Q : SourcePolynomial r} {m : ℝ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (h : finiteTest r μ (chart r 1 P)) (g : finiteTest r μ (chart r 1 Q)) :
      chartNorm r μ (composeChart r P Q) ≤ chartNorm r μ P * chartNorm r μ Q ∧
      ‖testIntegral r m (chart r 1 (composeChart r (reflected r P) Q)) Set.univ‖ ≤
        chartNorm r μ P * chartNorm r μ Q
  isometry {μ : ℝ} {P : SourcePolynomial r} (s : ℤ) :
      chartNorm r μ (timeShift r s P) = chartNorm r μ P ∧
      chartNorm r μ (reflected r P) = chartNorm r μ P
  word {k : ℕ} {d : ℕ} (c : r.gaugeConfig → ℂ) (f : r.gaugeConfig → Fin k → r.slots → ℂ)
      (hk : k ≤ d) : degreeAtMost r d (insertion r c f)
  four (μ : ℝ) : contactCost μ 4 = 1 + 6*μ + 3*μ^2
  cost {μ : ℝ} {P : SourcePolynomial r} {d : ℕ} (hp : 0 < μ) (z : ℂ) (hz : ‖z‖ = 1)
      (h : finiteTest r μ P) (hd : degreeAtMost r d P) :
      finiteTest r μ (chart r z P) ∧
        testNorm r μ (chart r z P) ≤ contactCost μ d * testNorm r μ P
  finite {μ : ℝ} {P : SourcePolynomial r} (hp : 0 < μ) (z : ℂ) (hz : ‖z‖ = 1) (h : finiteTest r μ P) :
      finiteTest r μ (chart r z P)
  separates {μ : ℝ} {P : SourcePolynomial r} (hp : 0 < μ) (ht : μ ≤ 1) (h : finiteTest r μ P) :
      chartNorm r μ P = 0 ↔ sameSource r P 0
  closed_product {μ : ℝ} {P Q : SourcePolynomial r} (hp : 0 < μ) (h : finiteTest r μ P) (g : finiteTest r μ Q) :
      finiteTest r μ (composeChart r P Q)
  pair_bound {μ : ℝ} {P Q : SourcePolynomial r} {d : ℕ} {m : ℝ} {d' : ℕ} (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
      (h : finiteTest r μ P) (g : finiteTest r μ Q)
      (hd : degreeAtMost r d P) (he : degreeAtMost r d' Q) :
      ‖testIntegral r m (chart r 1 (composeChart r (reflected r P) Q)) Set.univ‖ ≤
        (contactCost μ d * testNorm r μ P) * (contactCost μ d' * testNorm r μ Q)

end XuGap.Su2Construction
end
