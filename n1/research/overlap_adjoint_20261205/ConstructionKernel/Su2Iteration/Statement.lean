import Su2Iteration.Transported
import Su2Iteration.Entries

/-! Exact all-depth composition with all intermediate marked coefficients and the original axial change on each fiber. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open SeaRoots CliffordAlgebra ActualU1AdjointAlgebraU01

structure PathLaw : Prop where
  periods (r : FixedRegulator) (j : ℕ) :
    period r j = r.geometry.n * 3^j ∧ (refined r j).spacing * (3:ℝ)^j = r.spacing ∧
      (refined r j).beta = r.beta
  length (r : FixedRegulator) (j : ℕ) (e : Link r.geometry.n) : (edges r j e).length = 3^j
  steps (r : FixedRegulator) (j : ℕ) (e : Link r.geometry.n) :
    Walk e.2 (corner r j e.1) (edges r j e) (corner r j (advance e.1 e.2))
  link (r : FixedRegulator) (j : ℕ) (e : Link r.geometry.n) (U : Config (period r j)) :
    ((edges r j e).map U).prod = coarsen r j U e
  cuts (r : FixedRegulator) (j : ℕ) (e : Link r.geometry.n) :
    ((edges r j e).map (fun f => spinSeam f.1 f.2)).prod = spinSeam e.1 e.2
  gauge (r : FixedRegulator) (j : ℕ) (g : Frames (period r j)) (U : Config (period r j)) :
    coarsen r j (SeaRoots.gauge g U) =
      SeaRoots.gauge (g ∘ corner r j) (coarsen r j U)
  cover (r : FixedRegulator) (j : ℕ) : Function.Surjective (coarsen r j)
  unsolved {r : FixedRegulator} {j : ℕ} (h : History r j) (U : Config (period r j)) :
    (h.assemble.symm U).2 = coarsen r j U
  integral {r : FixedRegulator} {j : ℕ} {F : Config (period r j) → ℂ} (h : Bounded (period r j) F) :
    (∫ V, nested r j F V ∂linkMeasure r.geometry.n) = ∫ U, F U ∂linkMeasure (period r j)
  everyFiber {r : FixedRegulator} (A : Marks r) (j : ℕ) (D : Density (period r j)) (V : r.gaugeConfig) (p : Bra r.slots) :
    (inserted A j D).read V p =
      ∫ w, let U := (history r j).assemble (w,V)
           D.read U (transmit A j U p) ∂(history r j).law
  partialProduct (r : FixedRegulator) (j : ℕ) (i : ℕ) :
    HEq (coarsen r (j+i))
      (fun U => coarsen r j (coarsen (refined r j) i U))

structure DilationLaw : Prop where
  entry (r : FixedRegulator) (j : ℕ) (U : Config (period r j))
    (x : Site r.geometry.n) (y : Site (period r j)) (s t : Fin 4) (i k : Fin 3) :
    hierarchical r j U (x,s,i) (y,t,k) =
      if x = ancestor r j y ∧ s = t then
        (1/9:ℂ)^j * adMatrix (route r j U y) i k else 0
  realMatrix (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) : (hierarchical r j U)ᴴ = (hierarchical r j U)ᵀ
  isometry (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) :
    hierarchical r j U * (hierarchical r j U)ᴴ = 1
  chargeForm (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) :
    hierarchical r j U * (charge (n:=period r j))⁻¹ * (hierarchical r j U)ᵀ =
      (charge (n:=r.geometry.n))⁻¹
  chiral (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) :
    hierarchical r j U * chir (n:=period r j) = chir (n:=r.geometry.n) * hierarchical r j U
  physical (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) :
    dilation r j U = (((Real.sqrt 3:ℝ):ℂ)^j)⁻¹ • hierarchical r j U
  contact (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) :
    dilation r j U * (charge (n:=period r j))⁻¹ * (dilation r j U)ᵀ =
      ((3:ℂ)^j)⁻¹ • (charge (n:=r.geometry.n))⁻¹
  gauge (r : FixedRegulator) (j : ℕ) (g : Frames (period r j)) (U : Config (period r j)) :
    dilation r j (SeaRoots.gauge g U) * frame g =
      frame (g ∘ corner r j) * dilation r j U
  split (r : FixedRegulator) (j : ℕ) (i : ℕ) :
    HEq (hierarchical r (j+i)) (fun U =>
      hierarchical r j (coarsen (refined r j) i U) * hierarchical (refined r j) i U)

structure CompositionLaw : Prop where
  covarianceStep (j : ℕ) :
    covariance (j+1) = 1/3 + covariance j/3 ∧
    covariance (j+1) = covariance j + 1/3 * ((3:ℝ)^j)⁻¹
  positive (j : ℕ) : 0 < covariance (j+1)
  compose {n l m : ℕ} (V : Matrix (Slot n) (Slot l) ℂ) (a : ℂ) (h : V * (charge (n:=l))⁻¹ * Vᵀ = a • (charge (n:=n))⁻¹) (M : Matrix (Slot l) (Slot m) ℂ) (c d : ℂ) (p : Bra (Slot n)) :
    pull M c (pull V d p) = pull (V*M) (d+c*a) p
  one (r : FixedRegulator) (j : ℕ) :
    (covariance (j+1):ℂ)^(6*r.geometry.n^4) *
      gaussian r.geometry.n (covariance (j+1))⁻¹ 1 = 1
  centered {l : ℕ} (r : FixedRegulator) (j : ℕ) (p : Bra r.slots) (q : Bra (Slot l)) :
    integrateNoise r.geometry.n l (covariance (j+1))
      (ExteriorAlgebra.map (jointRow 0) p * ExteriorAlgebra.map (includeFine r.geometry.n l) q) =
      ((covariance (j+1):ℂ)^(6*r.geometry.n^4) *
        gaussian r.geometry.n (covariance (j+1))⁻¹ p) • q
  translate (r : FixedRegulator) (j : ℕ) (U : Config (period r j))
    (p : Bra r.slots) (q : Bra (Slot (period r j))) :
    integrateNoise r.geometry.n (period r j) (covariance j)
      (ExteriorAlgebra.map (jointRow (dilation r j U).vecMulLinear) p *
        ExteriorAlgebra.map (includeFine r.geometry.n (period r j)) q) =
      chain r j U p * q
  chainAction (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) (p : Bra r.slots) :
    chain r j U p = pull (dilation r j U) (covariance j) p
  addition (j i : ℕ) :
    covariance (j+i) = covariance j + covariance i * ((3:ℝ)^j)⁻¹
  composeActual (r : FixedRegulator) (j : ℕ) (i : ℕ) (U : Config (period (refined r j) i)) (p : Bra r.slots) :
    chain (refined r j) i U (chain r j (coarsen (refined r j) i U) p) =
      pull (dilation r j (coarsen (refined r j) i U) * dilation (refined r j) i U)
        (covariance (j+i)) p
  projection (r : FixedRegulator) (j : ℕ) (i : ℕ) (U : Config (period (refined r j) i)) :
    hierarchical (refined r j) i U *
      (hierarchical r j (coarsen (refined r j) i U) * hierarchical (refined r j) i U)ᴴ =
        (hierarchical r j (coarsen (refined r j) i U))ᵀ
  scalar (r : FixedRegulator) (j : ℕ) (i : ℕ) (U : Config (period (refined r j) i)) (u : Test (refined r j).slots) (v : Test r.slots) :
    (covariance i:ℂ) *
      contactForm (period r j) u (v ᵥ* dilation r j (coarsen (refined r j) i U)) =
      crossContact r j i U u v
  orderedPair (r : FixedRegulator) (j : ℕ) (i : ℕ) (U : Config (period (refined r j) i)) (u : Test (refined r j).slots) (v : Test r.slots) :
    chain (refined r j) i U (gen u * chain r j (coarsen (refined r j) i U) (gen v)) =
      gen (u ᵥ* dilation (refined r j) i U) *
        gen (v ᵥ* (dilation r j (coarsen (refined r j) i U) * dilation (refined r j) i U)) +
      crossContact r j i U u v • (1 : Bra (Slot (period (refined r j) i)))
  reversePair (r : FixedRegulator) (j : ℕ) (i : ℕ) (U : Config (period (refined r j) i)) (u : Test (refined r j).slots) (v : Test r.slots) :
    chain (refined r j) i U (chain r j (coarsen (refined r j) i U) (gen v) * gen u) =
      gen (v ᵥ* (dilation r j (coarsen (refined r j) i U) * dilation (refined r j) i U)) *
        gen (u ᵥ* dilation (refined r j) i U) -
      crossContact r j i U u v • (1 : Bra (Slot (period (refined r j) i)))

structure RetainedLaw : Prop where
  associative (r : FixedRegulator) (j : ℕ) (i : ℕ) :
    HEq (iterateBlock r (j+i))
      (fun D => iterateBlock r j (iterateBlock (refined r j) i D))
  sameKernel (r : FixedRegulator) (j : ℕ) (D : Density (period r j)) : inserted (unmarked r) j D = iterateBlock r j D
  fiber (r : FixedRegulator) (j : ℕ) (D : Density (period r j)) (V : r.gaugeConfig) (p : Bra r.slots) :
    (iterateBlock r j D).read V p =
      ∫ w, let U := (history r j).assemble (w,V)
           D.read U (pull (dilation r j U) (covariance j) p) ∂(history r j).law
  totalWeight (r : FixedRegulator) (j : ℕ) (D : Density (period r j)) : total (iterateBlock r j D) = total D
  physical (r : FixedRegulator) (j : ℕ) (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ}
    (h : finiteTest (refined r j) μ P) (V : r.gaugeConfig) (p : Bra r.slots) :
    (iterateBlock r j (microscopic (refined r j) m P h)).read V p =
      ∫ w, let U := (history r j).assemble (w,V)
           (gaugeDensity r.beta U:ℂ) * fieldKet U m
             (integrateNoise r.geometry.n (period r j) (covariance j)
               (ExteriorAlgebra.map (jointRow (dilation r j U).vecMulLinear) p *
                 ExteriorAlgebra.map (includeFine r.geometry.n (period r j)) (P U)))
        ∂(history r j).law
  event (r : FixedRegulator) (j : ℕ) (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ}
    (h : finiteTest (refined r j) μ P) {S : Set (refined r j).gaugeConfig}
    (hs : MeasurableSet S) :
    total (iterateBlock r j (restrict (microscopic (refined r j) m P h) hs)) /
      total (iterateBlock r j (microscopic (refined r j) m 1 (μ:=1) ⟨_,Presentation.unit _ _⟩)) =
      testIntegral (refined r j) m P S
  allMarks {r : FixedRegulator} (A : Marks r) (j : ℕ) {P : r.gaugeConfig → Bra r.slots}
    (h : Observable r.geometry.n r.slots P) :
    Observable (period r j) (Slot (period r j)) (fun U => transmit A j U (P (coarsen r j U)))
  pointwise {r : FixedRegulator} (A : Marks r) (j : ℕ) (D : Density (period r j)) (V : r.gaugeConfig) (p : Bra r.slots) :
    (inserted A j D).read V p = nested r j (fun U => D.read U (transmit A j U p)) V
  integral {r : FixedRegulator} (A : Marks r) (j : ℕ) (D : Density (period r j)) {P : r.gaugeConfig → Bra r.slots}
    (h : Observable r.geometry.n r.slots P) :
    (∫ V, (inserted A j D).read V (P V) ∂linkMeasure r.geometry.n) =
      ∫ U, D.read U (transmit A j U (P (coarsen r j U))) ∂linkMeasure (period r j)
  physicalMarks (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ) (P : SourcePolynomial (refined r j)) (A : Marks r) (p : Bra r.slots) {μ : ℝ} (h : finiteTest (refined r j) μ P) :
    (inserted A j (microscopic (refined r j) m P h)).read V p =
      onFiber r j V (testDensity (refined r j) m (transported r j A p * P))

structure TransportLaw : Prop where
  left {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0)
    (m : ℝ) (i : Slot n) (p : Bra (Slot n)) :
    fieldKet U m (gen (majoranaMatrix U m i) * p) =
      - fieldKet U m (contractLeft (coordinate i) p)
  trace {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0)
    (m : ℝ) (Q : Op n) (p : Bra (Slot n)) :
    fieldKet U m (variation Q p + pairedRows Q (majoranaMatrix U m) * p) =
      Q.trace * fieldKet U m p
  mass {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    pairedRows (axialQ U) (majoranaMatrix U m) = insertionMass U m
  ward (r : FixedRegulator) (U : r.gaugeConfig) (m : ℝ) (p : Bra r.slots) (ha : gaugeDensity r.beta U ≠ 0) :
    fieldKet U m (variation (axialQ U) p + insertionMass U m * p) =
      (indexValue r U:ℂ) * fieldKet U m p
  change (r : FixedRegulator) (U : r.gaugeConfig) (m : ℝ) (p : Bra r.slots) (ha : gaugeDensity r.beta U ≠ 0) (c : ℂ) :
    originalForm r.geometry.n ((rotation U c)ᵀ * majoranaMatrix U m * rotation U c)
      (ExteriorAlgebra.map (rotation U c).vecMulLinear p) =
      fieldKet U m p * Complex.exp (c * (indexValue r U:ℂ))
  massless (r : FixedRegulator) (U : r.gaugeConfig) (p : Bra r.slots) (ha : gaugeDensity r.beta U ≠ 0) (c : ℂ) :
    fieldKet U masslessTuning (ExteriorAlgebra.map (rotation U c).vecMulLinear p) =
      fieldKet U masslessTuning p * Complex.exp (c * (indexValue r U:ℂ))
  contact (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) (u : Test r.slots) (p : Bra r.slots) :
    gen (u ᵥ* (dilation r j U * axialQ U)) * chain r j U p =
      chain r j U (gen (u ᵥ* chir) * p) -
        (covariance j:ℂ) • chain r j U (contractLeft (contactForm r.geometry.n (u ᵥ* chir)) p) -
        gen (u ᵥ* (chir * dilation r j U * overlap U)) * chain r j U p
  derivative (r : FixedRegulator) (j : ℕ) (U : Config (period r j)) (p : Bra r.slots) :
    variation (axialQ U) (chain r j U p) =
      ∑ i, gen ((dilation r j U * axialQ U) i) * chain r j U (contractLeft (coordinate i) p)
  marks (r : FixedRegulator) (j : ℕ) (A : Marks r) (p : Bra r.slots) (V : Config (period r (j+1))) :
    variation (axialQ V) (transmit A (j+1) V p) =
      response (mean (n:=period r j) V) (1/3) (mean (n:=period r j) V * axialQ (n:=period r j * 3) V)
        (transmit A j (path (n:=period r j) V) p) * A.test (j+1) V +
      pull (mean (n:=period r j) V) (1/3) (transmit A j (path (n:=period r j) V) p) *
        variation (axialQ V) (A.test (j+1) V)
  transformedWeight (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ) (P : SourcePolynomial (refined r j)) (h : Regular (refined r j) P) (c : ℂ) :
    Bounded (period r j) (changeReading (refined r j) m P c) ∧
    onFiber r j V (changeReading (refined r j) m P c) =
      onFiber r j V (jacobianReading (refined r j) m P c)
  component (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ} (h : finiteTest (refined r j) μ P) (u : Test r.slots)
    (p : Bra r.slots) :
    Bounded (period r j) (testDensity (refined r j) m (remainderRow r j u p * P)) ∧
    current r j V m P u p =
      (iterateBlock r j (microscopic (refined r j) m P h)).read V (gen (u ᵥ* chir) * p) -
      (covariance j:ℂ) * (iterateBlock r j (microscopic (refined r j) m P h)).read V
        (contractLeft (contactForm r.geometry.n (u ᵥ* chir)) p) -
      onFiber r j V (testDensity (refined r j) m (remainderRow r j u p * P))
  divergenceIdentity (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ} (h : finiteTest (refined r j) μ P) (p : Bra r.slots) :
    (∑ i, current r j V m P (Pi.single i 1) (contractLeft (coordinate i) p)) +
    onFiber r j V (testDensity (refined r j) m
      (fun U => chain r j U p * variation (axialQ U) (P U))) +
    onFiber r j V (massReading (refined r j) m (fun U => chain r j U p * P U)) =
    onFiber r j V (indexReading (refined r j) m (fun U => chain r j U p * P U))
  allSources (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ} (h : finiteTest (refined r j) μ P) (A : Marks r) (p : Bra r.slots) :
    onFiber r j V (testDensity (refined r j) m
      (fun U => variation (axialQ U) (transmit A j U p) * P U)) +
    onFiber r j V (testDensity (refined r j) m
      (fun U => transmit A j U p * variation (axialQ U) (P U))) +
    onFiber r j V (massReading (refined r j) m (transported r j A p * P)) =
    onFiber r j V (indexReading (refined r j) m (transported r j A p * P))
  finiteChange (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ} (h : finiteTest (refined r j) μ P) (A : Marks r) (p : Bra r.slots) (c : ℂ) :
    Bounded (period r j) (transformed r j m P A p c) ∧
    onFiber r j V (transformed r j m P A p c) =
      (inserted A j (microscopic (refined r j) m P h)).read V p
  unitTest (r : FixedRegulator) (j : ℕ) (V : r.gaugeConfig) (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ} (h : finiteTest (refined r j) μ P) :
    onFiber r j V (testDensity (refined r j) m (fun U => variation (axialQ U) (P U))) +
    onFiber r j V (massReading (refined r j) m P) =
    onFiber r j V (indexReading (refined r j) m P)
  fineIdentity (r : FixedRegulator) (j : ℕ) (m : ℝ) (P : SourcePolynomial (refined r j)) {μ : ℝ} (h : finiteTest (refined r j) μ P) :
    (∫ V, onFiber r j V (testDensity (refined r j) m
      (fun U => variation (axialQ U) (P U))) ∂linkMeasure r.geometry.n) +
    (∫ V, onFiber r j V (massReading (refined r j) m P) ∂linkMeasure r.geometry.n) =
    ∫ U, indexReading (refined r j) m P U ∂linkMeasure (period r j)

end XuGap.Su2Construction.Block
end
