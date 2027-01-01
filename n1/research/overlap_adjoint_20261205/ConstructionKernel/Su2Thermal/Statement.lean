import Su2Thermal.Radius

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TestStatement.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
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
  empty {m : ℝ} (hm : 0 < m) :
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

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/TimeStatement.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
open Torus SeaRoots

structure TimeLaw (r : FixedRegulator) : Prop where
  site {n : Shape} (s : ℤ) (x : Site n) :
      (timeMove s).site x = (x.1,x.2.1,x.2.2.1,x.2.2.2 + cls n.time s)
  sign {n : Shape} (s : ℤ) (x : Site n) :
      (timeMove s).sgn x = turnSign n.time s (coord x 3)
  spin {n : Shape} (v : Test (Slot n)) (i : Slot n) :
      mirrorRow n v (mirrorSlot i) = star (v i) * mirrorSign i
  link {n : Shape} (U : Config n) (x : Site n) (d : Fin 4) :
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
      timeShift r (r.geometry.n.time:ℤ) (insertion r c f) = ((-1:ℂ)^k) • insertion r c f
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

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/ChartStatement.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
open Torus SeaRoots

structure ChartLaw (r : FixedRegulator) : Prop where
  form {n : Shape} (u v : Test (Slot n)) :
      contactForm n u v = (u ᵥ* (-charge⁻¹)) ⬝ᵥ v
  site {n : Shape} (i j : Slot n) :
      contactForm n (Pi.single i 1) (Pi.single j 1) =
        if i.1 = j.1 ∧ i.2.2 = j.2.2 then chargeSpin i.2.1 j.2.1 else 0
  field {n : Shape} (u v : Test (Slot n)) (U : Config n) (e : Even n.space) {β : ℝ} (h : gaugeDensity β U ≠ 0) :
      fieldWord U 1 2 ![u,v] = contactForm n u v
  length {n : Shape} (u v : Test (Slot n)) (e : Even n.space) :
      ‖contactForm n u v‖ ≤ len u * len v
  transport {n : Shape} (u v : Test (Slot n)) (e : Even n.space) (τ : Move n) :
      contactForm n (τ.row u) (τ.row v) = contactForm n u v
  conjugate {n : Shape} (u v : Test (Slot n)) (e : Even n.space) :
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

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/SmearStatement.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
open Torus

structure SmearLaw (r : FixedRegulator) : Prop where
  double_period (P : SourcePolynomial r) :
      timeShift r ((2*r.geometry.n.time:ℕ):ℤ) P = P
  residue {k : ℕ} (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
      timeWord r F (fun j => (windClass r.geometry.n.time t j).val) = timeWord r F t
  word {μ : ℝ} {k : ℕ} (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ)
      (h : ∀ j, finiteTest r μ (F j)) :
      finiteTest r μ (timeWord r F t) ∧
        testNorm r μ (timeWord r F t) ≤ ∏ j, testNorm r μ (F j)
  adjoint {k : ℕ} (F : Fin k → SourcePolynomial r) (t : Fin k → ℤ) :
      reflected r (timeWord r F t) =
        timeWord r (fun i => reflected r (F i.rev)) (fun i => -t i.rev)
  translate {k : ℕ} (s : ℤ) (F : Fin k → SourcePolynomial r)
      (t : Fin k → ℤ) :
      timeShift r s (timeWord r F t) = timeWord r F (fun i => s + t i)
  bound {μ : ℝ} {k : ℕ} {F : Fin k → SourcePolynomial r} {h : (Fin k → ℤ) → ℂ} (hF : ∀ j, finiteTest r μ (F j)) (hh : Summable (fun j => ‖h j‖)) :
      finiteTest r μ (smearTime r F h) ∧
        testNorm r μ (smearTime r F h) ≤ (∑' j, ‖h j‖) * ∏ j, testNorm r μ (F j)
  difference {μ : ℝ} {k : ℕ} {F : Fin k → SourcePolynomial r} {h g : (Fin k → ℤ) → ℂ} (hF : ∀ j, finiteTest r μ (F j))
      (hh : Summable (fun j => ‖h j‖)) (hg : Summable (fun j => ‖g j‖)) :
      testNorm r μ (smearTime r F h - smearTime r F g) ≤
        (∑' j, ‖h j - g j‖) * ∏ j, testNorm r μ (F j)
  limit {μ : ℝ} {k : ℕ} {F : Fin k → SourcePolynomial r} {h : (Fin k → ℤ) → ℂ} (hF : ∀ j, finiteTest r μ (F j)) (hh : Summable (fun j => ‖h j‖)) :
      Tendsto (fun S : Finset (Fin k → ℤ) =>
        testNorm r μ ((∑ t ∈ S, h t • timeWord r F t) - smearTime r F h)) atTop (𝓝 0)
  read {μ : ℝ} {k : ℕ} {F : Fin k → SourcePolynomial r} {h : (Fin k → ℤ) → ℂ} (m : ℝ) (S : Set r.gaugeConfig) (hF : ∀ j, finiteTest r μ (F j))
      (hh : Summable (fun j => ‖h j‖)) :
      HasSum (fun t => h t * testIntegral r m (timeWord r F t) S)
        (testIntegral r m (smearTime r F h) S)
  invariant {k : ℕ} {F : Fin k → SourcePolynomial r} (hF : ∀ j, invariantSource r (F j)) (h : (Fin k → ℤ) → ℂ) :
      invariantSource r (smearTime r F h)
  reflection {k : ℕ} (F : Fin k → SourcePolynomial r)
      (h : (Fin k → ℤ) → ℂ) :
      reflected r (smearTime r F h) =
        ∑ i : Fin k → Fin (2*r.geometry.n.time), star (windWeight (windClass r.geometry.n.time) h i) •
          timeWord r (fun j => reflected r (F j.rev)) (fun j => -((i j.rev).val : ℤ))
  shift {k : ℕ} (s : ℤ) (F : Fin k → SourcePolynomial r)
      (h : (Fin k → ℤ) → ℂ) :
      timeShift r s (smearTime r F h) =
        ∑ i : Fin k → Fin (2*r.geometry.n.time), windWeight (windClass r.geometry.n.time) h i •
          timeWord r F (fun j => s + (i j).val)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxStatement.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
open Torus

structure BoxLaw : Prop where
  vector {d : ℕ} {v : BoxVector} (hv : boxVector d v)
      (r s : FixedRegulator) (hr : 2*d < r.geometry.n.space) (hs : 2*d < s.geometry.n.space)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
      bridgeRow d r.geometry.n s.geometry.n (v r U) = v s V
  exterior {d : ℕ} {P : BoxTest} (hP : boxTest d P)
      (r s : FixedRegulator) (hr : 2*d < r.geometry.n.space) (hs : 2*d < s.geometry.n.space)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
      ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (P r U) = P s V
  recover {d : ℕ} {P : BoxTest} (hP : boxTest d P)
      (r s : FixedRegulator) (hr : 2*d < r.geometry.n.space) (hs : 2*d < s.geometry.n.space)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
      ExteriorAlgebra.map (bridgeRow d s.geometry.n r.geometry.n)
        (ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (P r U)) = P r U
  contact {d : ℕ} {u v : BoxVector} (h : boxVector d u) (g : boxVector d v) :
      cylinder d (fun r U => contactForm r.geometry.n (u r U) (v r U))
  ordered {d : ℕ} {X Y : BoxTest} (h : boxTest d X) (g : boxTest d Y) : boxTest d (X*Y)
  translated {d : ℕ} {X : BoxTest} {b : ℕ} {y : CoverSite} (h : boxTest d X) (hy : inCube b y) :
      boxTest (d+b) (fun r => moveSource r (Torus.translate y) (X r))
  time {d : ℕ} {X : BoxTest} (h : boxTest d X) (s : ℤ) :
      boxTest d (fun r => timeShift r s (X r))
  reflection {d : ℕ} {X : BoxTest} (h : boxTest d X) :
      boxTest d (fun r => reflected r (X r))
  words {d : ℕ} {k : ℕ} (F : Fin k → BoxTest) (t : Fin k → ℤ)
      (hf : ∀ i, boxTest d (F i)) :
      boxTest d (fun r => timeWord r (fun j => F j r) t)
  chart_change {d : ℕ} {X : BoxTest} (h : boxTest d X) (z : ℂ) :
      boxTest d (fun r => chart r z (X r))
  product {d : ℕ} {X Y : BoxTest} (h : boxTest d X) (g : boxTest d Y) :
      boxTest d (fun r => composeChart r (X r) (Y r))
  reflected_product {d : ℕ} {X Y : BoxTest} (h : boxTest d X) (g : boxTest d Y) :
      boxTest d (fun r => composeChart r (reflected r (X r)) (Y r))
  wick_bridge {d : ℕ} {X : BoxTest} (h : boxTest d X) (z : ℂ)
      (r s : FixedRegulator) (hr : 2*d < r.geometry.n.space) (hs : 2*d < s.geometry.n.space)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
      ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n)
          (wick r.geometry.n z (X r U)) =
        wick s.geometry.n z
          (ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (X r U))
  pair_bridge {d : ℕ} {X Y : BoxTest} (h : boxTest d X) (g : boxTest d Y)
      (r s : FixedRegulator) (hr : 2*d < r.geometry.n.space) (hs : 2*d < s.geometry.n.space)
      (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
      ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n)
          (composeChart r (reflected r (X r)) (Y r) U) =
        composeChart s (reflected s (X s)) (Y s) V
  hopping :
      boxRange 1 (fun _ U => wilsonH U)
  polynomial (k : ℕ) :
      boxRange (1+2*k) (fun _ U => partialOverlap k U)
  source {d : ℕ} {X : BoxTest} (h : boxTest d X) (k : ℕ) :
      boxTest (d+(1+2*k)) (fun r => dressSource r (partialOverlap k) (X r))

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/DressStatement.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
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

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/RadiusStatement.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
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

end Thermal.Su2Construction
end
end
