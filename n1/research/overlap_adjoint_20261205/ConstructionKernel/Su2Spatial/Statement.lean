import Su2Spatial.Quasilocal

/-! The sources and the quantifier order for the two limits. All readings
are limits of the same normalized interacting integral on actual boxes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram Torus
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500

/-- Full spatial cylinders at a fixed thermal period, with gauge invariance imposed after summation. -/
structure SpatialTestLaw : Prop where
  unit {b : ℕ} : physicalLocal b 1
  add {b : ℕ} {P Q : BoxTest} (h : physicalLocal b P) (g : physicalLocal b Q) :
    physicalLocal b (P+Q)
  smul {b : ℕ} {P : BoxTest} (h : physicalLocal b P) (z : ℂ) :
    physicalLocal b (z • P)
  mul {b : ℕ} {P Q : BoxTest} (h : physicalLocal b P) (g : physicalLocal b Q) :
    physicalLocal b (P*Q)
  translate {b d : ℕ} {P : BoxTest} {y : CoverSite} (h : physicalLocal b P) (hy : inCube d y) :
    physicalLocal (b+d) (fun r => moveSource r (Torus.translate y) (P r))
  reflection {b : ℕ} {P : BoxTest} (h : physicalLocal b P) :
    physicalLocal b (fun r => reflected r (P r))
  change {b : ℕ} {P : BoxTest} (h : physicalLocal b P) (z : ℂ) :
    physicalLocal b (fun r => chart r z (P r))
  compose {b : ℕ} {P Q : BoxTest} (h : physicalLocal b P) (g : physicalLocal b Q) :
    physicalLocal b (fun r => composeChart r (P r) (Q r))
  times {b k : ℕ} (F : Fin k → BoxTest) (t : Fin k → ℤ)
    (hf : ∀ i, physicalLocal b (F i)) :
    physicalLocal b (fun r => timeWord r (fun j => F j r) t)
  gauge {b : ℕ} {P : BoxTest} (h : physicalLocal b P) (r : FixedRegulator) (m : ℝ)
    (g : SeaRoots.Frames r.geometry.n) (U : r.gaugeConfig) :
    testDensity r m (P r) (SeaRoots.gauge g U) = testDensity r m (P r) U
  graded {d k : ℕ} (a c : BoxScalar) (x : Fin d → CoverSlot) (v : Fin k → CoverSlot) :
    localWord a x * localWord c v = ((-1:ℂ)^(d*k)) • (localWord c v * localWord a x)
  odd {k : ℕ} (r : ℕ → FixedRegulator) (m : ℝ) (hk : Odd k)
    (c : BoxScalar) (x : Fin k → CoverSlot) : spatialRead r m (localWord c x) = 0
  polynomial {b : ℕ} {P : BoxTest} (h : localTest b P) (p : ℕ) :
    ∃ d, localTest d (fun r => dressSource r (partialOverlap p) (P r))
  degree {b : ℕ} {P : BoxTest} (h : localTest b P) :
    ∃ d : ℕ, ∀ D ≥ d, ∀ s : FixedRegulator, degreeAtMost s D (P s)

/-- Finite four-dimensional supports including arbitrary bounded Borel functions of the actual links. -/
structure CellTestLaw : Prop where
  unit {b : ℕ} : physicalCell b 1
  add {b : ℕ} {P Q : BoxTest} (h : physicalCell b P) (g : physicalCell b Q) :
    physicalCell b (P+Q)
  smul {b : ℕ} {P : BoxTest} (h : physicalCell b P) (z : ℂ) :
    physicalCell b (z • P)
  mul {b : ℕ} {P Q : BoxTest} (h : physicalCell b P) (g : physicalCell b Q) :
    physicalCell b (P*Q)
  translate {b d : ℕ} {P : BoxTest} {y : CoverSite} (h : physicalCell b P) (hy : inCell d y) :
    physicalCell (b+d) (fun r => moveSource r (Torus.translate y) (P r))
  reflection {b : ℕ} {P : BoxTest} (h : physicalCell b P) :
    physicalCell (b+1) (fun r => reflected r (P r))
  change {b : ℕ} {P : BoxTest} (h : physicalCell b P) (z : ℂ) :
    physicalCell b (fun r => chart r z (P r))
  compose {b : ℕ} {P Q : BoxTest} (h : physicalCell b P) (g : physicalCell b Q) :
    physicalCell b (fun r => composeChart r (P r) (Q r))
  times {b k : ℕ} (F : Fin k → BoxTest) (t : Fin k → ℤ)
    (hf : ∀ i, physicalCell b (F i)) :
    ∃ d, physicalCell d (fun r => timeWord r (fun j => F j r) t)
  spatial {b : ℕ} {P : BoxTest} (h : physicalCell b P) : physicalLocal b P
  borel {b : ℕ} {f : (CellLink b → SU2) → ℂ} (hf : Measurable f)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) : boundedBorel (cellScalar f)
  locality {b : ℕ} (f : (CellLink b → SU2) → ℂ) : cellCylinder b (cellScalar f)
  placement {b : ℕ} {c : BoxScalar} (hc : cellCylinder b c) (hb : boundedBorel c) :
    ∃ f : (CellLink b → SU2) → ℂ, Measurable f ∧ (∃ M : ℝ, ∀ W, ‖f W‖ ≤ M) ∧
      ∀ r : FixedRegulator, surrounds b r.geometry.n → c r = cellScalar f r
  moving {b k : ℕ} {c : BoxScalar} (v : Fin k → BoxVector) (hc : cellCylinder b c)
    (hb : boundedBorel c) (hv : ∀ i, cellVector b (v i)) :
    cellTest b (fun r => insertion r (c r) (fun U i => v i r U))
  polynomial {b : ℕ} {P : BoxTest} (h : cellTest b P) (p : ℕ) :
    cellTest (b+(1+2*p)) (fun r => dressSource r (partialOverlap p) (P r))
  odd {k : ℕ} (R : ℕ → ℕ → FixedRegulator) (m : ℝ) (hk : Odd k)
    (c : BoxScalar) (x : Fin k → CoverSlot) : zeroTemperature R m (localWord c x) = 0

/-- Closure in the actual volume-dependent norms, before choosing any subsequences. -/
structure QuasilocalLaw : Prop where
  contains {b : ℕ} {P : BoxTest} {m : ℝ} (h : cellTest b P) : quasilocal m P
  add {m : ℝ} {P Q : BoxTest} (h : quasilocal m P) (g : quasilocal m Q) : quasilocal m (P+Q)
  smul {m : ℝ} {P : BoxTest} (h : quasilocal m P) (z : ℂ) : quasilocal m (z • P)
  mul {m : ℝ} {P Q : BoxTest} (h : quasilocal m P) (g : quasilocal m Q) : quasilocal m (P*Q)
  full {m : ℝ} {P : BoxTest} (h : quasilocal m P) (hm : 0 < m) (hu : m ≤ 1) :
    quasilocal m (fun r => dressSource r overlap (P r))
  translate {m : ℝ} {P : BoxTest} (h : quasilocal m P) (y : CoverSite) :
    quasilocal m (fun r => moveSource r (Torus.translate y) (P r))
  reflect {m : ℝ} {P : BoxTest} (h : quasilocal m P) :
    quasilocal m (fun r => reflected r (P r))
  time {m : ℝ} {P : BoxTest} (h : quasilocal m P) (t : ℤ) :
    quasilocal m (fun r => timeShift r t (P r))
  times {m : ℝ} {k : ℕ} {F : Fin k → BoxTest} (h : ∀ i, quasilocal m (F i)) (t : Fin k → ℤ) :
    quasilocal m (fun r => timeWord r (fun i => F i r) t)
  smear {m : ℝ} {k : ℕ} {F : Fin k → BoxTest} (h : ∀ i, quasilocal m (F i))
    {a : (Fin k → ℤ) → ℂ} (ha : Summable (fun t => ‖a t‖)) :
    quasilocal m (fun r => smearTime r (fun i => F i r) a)
  tail {m : ℝ} {k : ℕ} {r : FixedRegulator} {F : Fin k → SourcePolynomial r}
    {h : (Fin k → ℤ) → ℂ} (hf : ∀ i, finiteTest r m (F i)) (hh : Summable (fun t => ‖h t‖))
    (S : Finset (Fin k → ℤ)) :
    testNorm r m (smearTime r F h - ∑ t ∈ S, h t • timeWord r F t) ≤
      ((∑' t, ‖h t‖) - ∑ t ∈ S, ‖h t‖) * ∏ i, testNorm r m (F i)

/-- The common spatial limit at one fixed period. -/
structure SpatialLimitLaw (r : ℕ → FixedRegulator) (m : ℝ) : Prop where
  converges {b : ℕ} {P : BoxTest} (h : localTest b P) :
    Tendsto (fun n => testIntegral (r n) m (P (r n)) Set.univ) atTop (𝓝 (spatialRead r m P))
  normalized :
    spatialRead r m 1 = 1
  linear {b d : ℕ} {P Q : BoxTest} (h : localTest b P) (g : localTest d Q)
    (z w : ℂ) : spatialRead r m (z • P + w • Q) = z * spatialRead r m P + w * spatialRead r m Q
  translated {b d : ℕ} {P : BoxTest} (h : localTest b P)
    {y : CoverSite} (hy : inCube d y) :
    spatialRead r m (fun s => moveSource s (Torus.translate y) (P s)) = spatialRead r m P
  adjoint {b : ℕ} {P : BoxTest} (h : localTest b P) :
    spatialRead r m (fun s => reflected s (P s)) = star (spatialRead r m P)
  pair {b d : ℕ} {P Q : BoxTest} (h : localTest b P) (g : localTest d Q) :
    Tendsto (fun j => timePair (r j) m (P (r j)) (Q (r j))) atTop (𝓝 (spatialPair r m P Q))
  hermitian {b d : ℕ} {P Q : BoxTest} (h : localTest b P) (g : localTest d Q) :
    spatialPair r m P Q = star (spatialPair r m Q P)
  defect {b : ℕ} {P : BoxTest} (h : localTest b P) :
    Tendsto (fun j => max 0 (-(timePair (r j) m (P (r j)) (P (r j))).re))
      atTop (𝓝 (max 0 (-(spatialPair r m P P).re)))
  lower {b : ℕ} {P : BoxTest} (h : localTest b P) {e : ℝ}
    (he : ∀ᶠ j in atTop, -e ≤ (timePair (r j) m (P (r j)) (P (r j))).re) :
    -e ≤ (spatialPair r m P P).re
  uniform {b : ℕ} {P : BoxTest} (h : localTest b P) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ j, testNorm (r j) m (P (r j)) ≤ M ∧
        ‖testIntegral (r j) m (P (r j)) Set.univ‖ ≤ M ∧
        ‖timePair (r j) m (P (r j)) (P (r j))‖ ≤ M^2 ∧
        max 0 (-(timePair (r j) m (P (r j)) (P (r j))).re) ≤ M^2) ∧
      ‖spatialRead r m P‖ ≤ M ∧ ‖spatialPair r m P P‖ ≤ M^2 ∧
      max 0 (-(spatialPair r m P P).re) ≤ M^2
  smear {b k : ℕ} {F : Fin k → BoxTest}
    (hf : ∀ i, localTest b (F i)) :
    ∃ B : Fin k → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ h : (Fin k → ℤ) → ℂ, Summable (fun t => ‖h t‖) →
        let P : BoxTest := fun s => smearTime s (fun i => F i s) h
        HasSum (fun t => h t * spatialRead r m (fun s => timeWord s (fun i => F i s) t))
          (spatialRead r m P) ∧
        ‖spatialRead r m P‖ ≤ (∑' t, ‖h t‖) * ∏ i, B i ∧
        Tendsto (fun j => testIntegral (r j) m (P (r j)) Set.univ)
          atTop (𝓝 (spatialRead r m P))

/-- The second limit. The sign of a limiting diagonal is not assumed. -/
structure ThermalLimitLaw (R : ℕ → ℕ → FixedRegulator) (m : ℝ) : Prop where
  converges {b : ℕ} {P : BoxTest} (h : cellTest b P) :
    Tendsto (fun t => spatialRead (R t) m P) atTop (𝓝 (zeroTemperature R m P))
  joint {b : ℕ} {P : BoxTest} (h : cellTest b P) :
    Tendsto (fun p : ℕ × ℕ => testIntegral (R p.1 p.2) m (P (R p.1 p.2)) Set.univ)
      (atTop.curry atTop) (𝓝 (zeroTemperature R m P))
  normalized : zeroTemperature R m 1 = 1
  linear {b d : ℕ} {P Q : BoxTest} (h : cellTest b P) (g : cellTest d Q) (z w : ℂ) :
    zeroTemperature R m (z • P + w • Q) = z * zeroTemperature R m P + w * zeroTemperature R m Q
  translated {b d : ℕ} {P : BoxTest} (h : cellTest b P) {y : CoverSite} (hy : inCell d y) :
    zeroTemperature R m (fun s => moveSource s (Torus.translate y) (P s)) =
    zeroTemperature R m P
  adjoint {b : ℕ} {P : BoxTest} (h : cellTest b P) :
    zeroTemperature R m (fun s => reflected s (P s)) = star (zeroTemperature R m P)
  pair {b d : ℕ} {P Q : BoxTest} (h : cellTest b P) (g : cellTest d Q) :
    Tendsto (fun t => spatialPair (R t) m P Q) atTop (𝓝 (zeroPair R m P Q))
  hermitian {b d : ℕ} {P Q : BoxTest} (h : cellTest b P) (g : cellTest d Q) : zeroPair R m P Q = star (zeroPair R m Q P)
  pairLimit {b d : ℕ} {P Q : BoxTest} (h : cellTest b P) (g : cellTest d Q) :
    Tendsto (fun p : ℕ × ℕ => timePair (R p.1 p.2) m (P (R p.1 p.2)) (Q (R p.1 p.2)))
      (atTop.curry atTop) (𝓝 (zeroPair R m P Q))
  defect {b : ℕ} {P : BoxTest} (h : cellTest b P) :
    Tendsto (fun t => max 0 (-(spatialPair (R t) m P P).re))
      atTop (𝓝 (max 0 (-(zeroPair R m P P).re)))
  lower {b : ℕ} {P : BoxTest} (h : cellTest b P) {e : ℝ}
    (he : ∀ᶠ t in atTop, ∀ᶠ j in atTop, -e ≤ (timePair (R t j) m (P (R t j)) (P (R t j))).re) :
    -e ≤ (zeroPair R m P P).re
  uniform {b : ℕ} {P : BoxTest} (h : cellTest b P) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ s : FixedRegulator, surrounds b s.geometry.n →
        testNorm s m (P s) ≤ M ∧ ‖testIntegral s m (P s) Set.univ‖ ≤ M ∧
        ‖timePair s m (P s) (P s)‖ ≤ M^2 ∧ max 0 (-(timePair s m (P s) (P s)).re) ≤ M^2) ∧
      (∀ᶠ t in atTop, ‖spatialRead (R t) m P‖ ≤ M ∧
        ‖spatialPair (R t) m P P‖ ≤ M^2 ∧ max 0 (-(spatialPair (R t) m P P).re) ≤ M^2) ∧
      ‖zeroTemperature R m P‖ ≤ M ∧ ‖zeroPair R m P P‖ ≤ M^2 ∧
        max 0 (-(zeroPair R m P P).re) ≤ M^2
  smear {b k : ℕ} {F : Fin k → BoxTest} (hf : ∀ i, cellTest b (F i)) :
    ∃ B : Fin k → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ h : (Fin k → ℤ) → ℂ, Summable (fun t => ‖h t‖) →
        let P : BoxTest := fun s => smearTime s (fun i => F i s) h
        HasSum (fun t => h t * zeroTemperature R m (fun s => timeWord s (fun i => F i s) t))
          (zeroTemperature R m P) ∧
        ‖zeroTemperature R m P‖ ≤ (∑' t, ‖h t‖) * ∏ i, B i ∧
        Tendsto (fun t => spatialRead (R t) m P) atTop (𝓝 (zeroTemperature R m P))
  innerExtended {P : BoxTest} (h : quasilocal m P) (t : ℕ) :
    Tendsto (fun j => testIntegral (R t j) m (P (R t j)) Set.univ) atTop
      (𝓝 (spatialRead (R t) m P))
  extended {P : BoxTest} (h : quasilocal m P) :
    Tendsto (fun t => spatialRead (R t) m P) atTop (𝓝 (zeroTemperature R m P))
  nested {P : BoxTest} (h : quasilocal m P) :
    Tendsto (fun p : ℕ × ℕ => testIntegral (R p.1 p.2) m (P (R p.1 p.2)) Set.univ)
      (atTop.curry atTop) (𝓝 (zeroTemperature R m P))
  linearExtended {P Q : BoxTest} (h : quasilocal m P) (g : quasilocal m Q) (z w : ℂ) :
    zeroTemperature R m (z • P + w • Q) = z * zeroTemperature R m P + w * zeroTemperature R m Q
  translationExtended {P : BoxTest} (h : quasilocal m P) (y : CoverSite) :
    zeroTemperature R m (fun s => moveSource s (Torus.translate y) (P s)) =
    zeroTemperature R m P
  adjointExtended {P : BoxTest} (h : quasilocal m P) :
    zeroTemperature R m (fun s => reflected s (P s)) = star (zeroTemperature R m P)
  pairExtended {P Q : BoxTest} (h : quasilocal m P) (g : quasilocal m Q) :
    Tendsto (fun t => spatialPair (R t) m P Q) atTop (𝓝 (zeroPair R m P Q)) ∧
    Tendsto (fun p : ℕ × ℕ => timePair (R p.1 p.2) m (P (R p.1 p.2)) (Q (R p.1 p.2)))
      (atTop.curry atTop) (𝓝 (zeroPair R m P Q)) ∧
    zeroPair R m P Q = star (zeroPair R m Q P)
  defectExtended {P : BoxTest} (h : quasilocal m P) :
    Tendsto (fun p : ℕ × ℕ => max 0 (-(timePair (R p.1 p.2) m
      (P (R p.1 p.2)) (P (R p.1 p.2))).re)) (atTop.curry atTop)
        (𝓝 (max 0 (-(zeroPair R m P P).re)))

/-- Uniform absolute continuity for arbitrary injective placements of a fixed number of links. -/
structure MarginalLaw : Prop where
  floor (β m : ℝ) (hm : 0 < m) (ht : m ≤ 1) :
    ∃ q : ℝ, 0 < q ∧ ∀ r : FixedRegulator, r.beta = β →
      q ^ Fintype.card (Site r.geometry.n) ≤ massZ r m
  pressure (β m : ℝ) (hm : 0 < m) (ht : m ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : FixedRegulator, r.beta = β → ∀ U : r.gaugeConfig,
      massWeight r m U / massZ r m ≤ Real.exp (Fintype.card (Site r.geometry.n) * C)
  entropy (I : Type) [Fintype I]
    (β m : ℝ) (hm : 0 < m) (ht : m ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ A : Set (I → SU2), MeasurableSet A →
      (Measure.pi (fun _ : I => gaugeHaar)).real A ≤ Real.exp (-t) →
      ∀ r : FixedRegulator, r.beta = β → ∀ f : I → Link r.geometry.n, Function.Injective f →
        t * (∫ U in (fun U => U ∘ f) ⁻¹' A,
          massWeight r m U / massZ r m ∂linkMeasure r.geometry.n) ≤ K
  uniform (I : Type) [Fintype I]
    (β m : ℝ) (hm : 0 < m) (ht : m ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set (I → SU2), MeasurableSet A →
      (Measure.pi (fun _ : I => gaugeHaar)).real A ≤ δ →
      ∀ r : FixedRegulator, r.beta = β → ∀ f : I → Link r.geometry.n, Function.Injective f →
        (∫ U in (fun U => U ∘ f) ⁻¹' A,
          massWeight r m U / massZ r m ∂linkMeasure r.geometry.n) < ε

end Thermal.Su2Construction
end
