import Su2Joint.Rescale

/-! The full exterior norm and the unnormalized conditional operator on the original SU(2) density. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Block CliffordAlgebra

structure ExteriorLaw : Prop where
  finite {I : Type} (s : Size I) (p : Bra I) : ∃ x, Decomposition s p x
  nonneg {I : Type} (s : Size I) (p : Bra I) : 0 ≤ exterior s p
  unit {I : Type} (s : Size I) : exterior s 1 ≤ 1
  letter {I : Type} (s : Size I) (u : Test I) : exterior s (gen u) ≤ s.cost u
  separation {I : Type} (s : Size I) (p : Bra I) [Fintype I] : exterior s p = 0 ↔ p = 0
  add {I : Type} (s : Size I) (p q : Bra I) : exterior s (p+q) ≤ exterior s p + exterior s q
  product {I : Type} (s : Size I) (p q : Bra I) : exterior s (p*q) ≤ exterior s p * exterior s q
  homogeneous {I : Type} (s : Size I) (p : Bra I) (z : ℂ) : exterior s (z • p) = ‖z‖ * exterior s p
  dual {I : Type} [Fintype I] (s : Size I) (p : Bra I) :
    ∃ φ : Ket I, (∀ q, ‖φ q‖ ≤ exterior s q) ∧ ‖φ p‖ = exterior s p
  gaugeBound {n : ℕ} {I : Type} {P : Config n → Bra I} (s : Size I) (h : Observable n I P) : BddAbove (Set.range (fun U => exterior s (P U)))
  gaugeNonneg {n : ℕ} {I : Type} {P : Config n → Bra I} (s : Size I) (h : Observable n I P) : 0 ≤ uniform s P
  gaugeSeparation {n : ℕ} {I : Type} {P : Config n → Bra I} (s : Size I) [Fintype I] (h : Observable n I P) :
    uniform s P = 0 ↔ P = 0
  gaugeAdd {n : ℕ} {I : Type} {P Q : Config n → Bra I} (s : Size I) (h : Observable n I P) (g : Observable n I Q) :
    uniform s (P+Q) ≤ uniform s P + uniform s Q
  gaugeProduct {n : ℕ} {I : Type} {P Q : Config n → Bra I} (s : Size I) (h : Observable n I P) (g : Observable n I Q) :
    uniform s (P*Q) ≤ uniform s P * uniform s Q
  gaugeScalar {n : ℕ} {I : Type} {P : Config n → Bra I} (s : Size I) (h : Observable n I P) (z : ℂ) :
    uniform s (z • P) = ‖z‖ * uniform s P
  gaugeAverage {n : ℕ} {I : Type} (s : Size I) [Fintype I] {F : Config (n*3) → Bra I} (h : Observable (n*3) I F) :
    uniform s (integrate h) ≤ uniform s F
  tags {I J : Type} [Fintype I] [Fintype J] (ρ : Weights J) (p : Bra I) :
    exterior (rowSize I ρ (h:=2) (by norm_num)) (ExteriorAlgebra.map (physicalRows I J) p) =
      exterior (spinSize I (h:=2) (by norm_num)) p

structure GaussianLaw : Prop where
  gram {n : ℕ} [NeZero n] (e : Even n) {k : ℕ} (f : Fin k → Test (Slot n)) :
    ‖Block.empty n (wick n (-1) (blade f))‖ ≤ ∏ i, len (f i)
  moments {n : ℕ} (J : Type) [NeZero n] (e : Even n) (s : Size J) {k : ℕ} (f : Fin k → Test (Slot n)) :
    exterior s (expectation n J (ExteriorAlgebra.map (center n J) (blade f))) ≤
      ∏ i, len (f i)
  complete {n : ℕ} {I J : Type} [NeZero n] (e : Even n) (s : Size J) (A : Test I →ₗ[ℂ] Split n J) (t : Size I)
    (ha : ∀ u, len (A u).1 + s.cost (A u).2 ≤ t.cost u) (p : Bra I) :
    exterior s (gaussianMap A p) ≤ exterior t p
  normalization {n : ℕ} [NeZero n] (e : Even n) (p : Bra (Slot n)) :
    reference n p = (2:ℂ)⁻¹^(6*n^4) * gaussian n 2 p
  scalar (n : ℕ) : reference n 1 = 1
  pair {n : ℕ} (u v : Test (Slot n)) :
    reference n (gen u * gen v) = (1/2:ℂ) * contactForm n u v
  idempotent {n : ℕ} (U : Config (n*3)) : projection U * projection U = projection U
  symmetric {n : ℕ} (U : Config (n*3)) : (projection U)ᴴ = projection U
  noise {n : ℕ} (U : Config (n*3)) : spread U * spread U =
    (1/2:ℂ) • (1 : Op (n*3)) - (1/6:ℂ) • projection U
  energy {n : ℕ} (U : Config (n*3)) (v : Test (Slot (n*3))) :
    len (v ᵥ* spread U) ^ 2 = (1/2:ℝ) * len v ^ 2 -
      (1/6:ℝ) * len (v ᵥ* (average U)ᵀ) ^ 2
  conditionalMatrix {n : ℕ} (U : Config (n*3)) :
    spread U * charge * (spread U)ᵀ =
      (1/2:ℂ) • charge - (1/2:ℂ) • ((mean U)ᵀ * charge * mean U)
  radius : (Real.sqrt 2)⁻¹ + 2 * (Real.sqrt 3)⁻¹ < 39/20 ∧ (39:ℝ)/20 < 2
  rowBound {n : ℕ} (U : Config (n*3)) (v : Test (Slot (n*3))) :
    len (v ᵥ* spread U) + 2 * len (v ᵥ* (mean U)ᵀ) ≤ 2 * len v
  stationaryLaw {n : ℕ} (U : Config (n*3)) (p : Bra (Slot n)) :
    reference (n*3) (pull (mean U) (1/3) p) = reference n p
  bilinear {n : ℕ} (U : Config (n*3)) (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    reference (n*3) (pull (mean U) (1/3) p * q) = reference n (p * conditional U q)
  contraction {n : ℕ} (U : Config (n*3)) [NeZero n] (e : Even n) (p : Bra (Slot (n*3))) :
    exterior (spinSize (Slot n) (h:=2) (by norm_num)) (conditional U p) ≤
      exterior (spinSize (Slot (n*3)) (h:=2) (by norm_num)) p
  sourceContraction {n : ℕ} {J : Type} (U : Config (n*3)) [NeZero n] [Fintype J] (ρ : Weights J) (e : Even n) (p : Bra (Slot (n*3) ⊕ J)) :
    exterior (rowSize (Slot n) ρ (h:=2) (by norm_num)) (tagged U J p) ≤
      exterior (rowSize (Slot (n*3)) ρ (h:=2) (by norm_num)) p

structure DensityLaw : Prop where
  physical {n : ℕ} (D : Relative (n*3)) : (push D).physical = block D.physical
  conditionalCost {n : ℕ} [NeZero n] (e : Even n) (D : Relative (n*3)) : (push D).cost ≤ D.cost
  allTags {n : ℕ} {J : Type} [Fintype J] [NeZero n] (ρ : Weights J) (e : Even n)
    {P : Config (n*3) → Bra (Slot (n*3) ⊕ J)} (h : Observable (n*3) (Slot (n*3) ⊕ J) P) :
    uniform (rowSize (Slot n) ρ (h:=2) (by norm_num)) (integrate (tagged_observable h)) ≤
      uniform (rowSize (Slot (n*3)) ρ (h:=2) (by norm_num)) P
  arbitraryDepth (r : FixedRegulator) (j : ℕ) (D : Relative (Block.period r j)) : (tower r j D).cost ≤ D.cost
  sameAction (r : FixedRegulator) (j : ℕ) (D : Relative (Block.period r j)) :
    (tower r j D).physical = iterateBlock r j D.physical
  volume (r : FixedRegulator) (j : ℕ) (K : ℝ) :
    K * (Block.period r j:ℝ)^4 = ((81:ℝ)^j * K) * (r.geometry.n:ℝ)^4
  matrixNorm {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    ‖difference U m‖ ≤ (|m-3| + |m-1|)/2
  smallMatrix {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0)
    {m : ℝ} (hm : m ∈ Set.Icc (0:ℝ) 1) : ‖difference U m‖ ≤ 2-m
  bump (u : SU2) : cutoffBump (fundamental u) ≤ Real.exp (-1)
  collarCost (u : SU2) : collar (fundamental u) ≤ Real.exp (-2)
  gaugeWeight {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β) (U : Config n) :
    gaugeDensity β U ≤ Real.exp ((6*β - 12) * (n:ℝ)^4)
  exponential {n : ℕ} (A : Op n) :
    exterior (spinSize (Slot n) (h:=2) (by norm_num)) (weight A) ≤
      Real.exp (24 * ‖A‖ * (n:ℝ)^4)
  allPolynomials {n : ℕ} [NeZero n] (e : Even n) {β : ℝ} {U : Config n} (h : gaugeDensity β U ≠ 0) (m : ℝ) :
    weighted (difference U m) = fieldKet U m
  originalReading (r : FixedRegulator) (m : ℝ) (U : r.gaugeConfig) (p : Bra r.slots) :
    (actual r m).physical.read U p = (gaugeDensity r.beta U:ℂ) * fieldKet U m p
  originalMeasure (r : FixedRegulator) (m : ℝ) :
    (actual r m).physical = microscopic r m 1 (μ:=1) ⟨_,Presentation.unit _ _⟩
  spectator {n : ℕ} (D : Relative n) {P : Config n → Bra (Slot n)}
    (h : Observable n (Slot n) P) :
    (multiply D h).physical = mark D.physical h
  insertionNorm {n : ℕ} (D : Relative n) {P : Config n → Bra (Slot n)}
    (h : Observable n (Slot n) P) :
    (multiply D h).cost ≤ uniform (spinSize (Slot n) (h:=2) (by norm_num)) P * D.cost
  generalPrice (r : FixedRegulator) (m : ℝ) : (actual r m).cost ≤ Real.exp
    ((6*Real.log 2 + 6*r.beta - 12 + 24*((|m-3| + |m-1|)/2)) * (r.geometry.n:ℝ)^4)
  unitRange (r : FixedRegulator) (m : ℝ) (hm : m ∈ Set.Icc (0:ℝ) 1) : (actual r m).cost ≤ Real.exp
    ((6*Real.log 2 + 6*r.beta - 12 + 24*(2-m)) * (r.geometry.n:ℝ)^4)
  towerBound (r : FixedRegulator) (m : ℝ) (j : ℕ) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    (tower r j (actual (refined r j) m)).cost ≤ Real.exp
      ((81^j * (6*Real.log 2 + 6*r.beta - 12 + 24*(2-m))) * (r.geometry.n:ℝ)^4)

structure SourceLaw : Prop where
  extraction {n : ℕ} {J : Type} (U : Config (n*3)) (L : List J) (p : Bra (Slot (n*3) ⊕ J)) :
    coefficient (Slot n) L (tagged U J p) =
      conditional U (coefficient (Slot (n*3)) L p)
  retained {J : Type} [Fintype J] (r : FixedRegulator) (j : ℕ) (D : Tagged (Block.period r j) J) (L : List J) :
    (recorded r j D).extract L = tower r j (D.extract L)
  retainedPhysical {J : Type} [Fintype J] (r : FixedRegulator) (j : ℕ) (D : Tagged (Block.period r j) J) (L : List J) :
    ((recorded r j D).extract L).physical = iterateBlock r j (D.extract L).physical
  sourceSign {n : ℕ} {J : Type} [DecidableEq J] (f : J → Test (Slot n)) (L : List J) (h : L.Nodup)
    {k : ℕ} (q : Fin k → J) (hq : ∀ j, q j ∈ L) (p : Bra (Slot n)) :
    coefficient (Slot n) (List.ofFn q) (supplied f L p) =
      ((-1:ℂ)^(k*(k-1)/2)) • (blade (f ∘ q) * p)
  ordered {J : Type} [DecidableEq J] [Fintype J] (r : FixedRegulator) (m : ℝ) (R : r.gaugeConfig → J → Test r.slots) (b : ∀ j i, Bounded r.geometry.n (fun U => R U j i)) (U : r.gaugeConfig) {k : ℕ} (q : Fin k → J) :
    ((loadRows R b (actual r m)).extract (List.ofFn q)).physical.read U 1 =
      (gaugeDensity r.beta U:ℂ) * leftSourceCoefficient U m k (R U ∘ q)
  price {J : Type} [DecidableEq J] [Fintype J] (r : FixedRegulator) (m : ℝ) (R : r.gaugeConfig → J → Test r.slots) (b : ∀ j i, Bounded r.geometry.n (fun U => R U j i)) (ρ : Weights J) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    (loadRows R b (actual r m)).cost ρ ≤ Real.exp
      ((6 * Real.log 2 + 6*r.beta - 12 + 24*(2-m)) * (r.geometry.n:ℝ)^4 +
        2 * ∑ j, ρ.value j * (⨆ U, len (R U j)))
  finalPrice {J : Type} [DecidableEq J] [Fintype J] (r : FixedRegulator) (j : ℕ) (m : ℝ) (F : Config (Block.period r j) → J → Test (Slot (Block.period r j))) (b : ∀ t i, Bounded (Block.period r j) (fun U => F U t i)) (ρ : Weights J) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    (recorded r j (loadRows F b (actual (refined r j) m))).cost ρ ≤
      Real.exp ((81^j * (6 * Real.log 2 + 6*r.beta - 12 + 24*(2-m))) * (r.geometry.n:ℝ)^4 +
        2 * ∑ t, ρ.value t * (⨆ U, len (F U t)))
  allFibers {J : Type} [DecidableEq J] [Fintype J] (r : FixedRegulator) (j : ℕ) (m : ℝ) (F : Config (Block.period r j) → J → Test (Slot (Block.period r j))) (b : ∀ t i, Bounded (Block.period r j) (fun U => F U t i)) (V : r.gaugeConfig) {k : ℕ} (q : Fin k → J) (p : Bra r.slots) :
    ((recorded r j (loadRows F b (actual (refined r j) m))).extract
      (List.ofFn q)).physical.read V p =
    ∫ w, let U := (history r j).assemble (w,V)
         (-1:ℂ)^(k*(k-1)/2) * ((gaugeDensity r.beta U:ℂ) *
           fieldKet U m (pull (Block.dilation r j U) (covariance j) p * blade (F U ∘ q)))
      ∂(history r j).law

structure RescalingLaw : Prop where
  interchange (r : FixedRegulator) (j : ℕ) (U : Config (Block.period r j)) (p : Bra r.slots) (q : Bra (Slot (Block.period r j))) :
    reference r.geometry.n (p * backward r j U q) =
      reference (Block.period r j) (chain r j U p * q)
  norm (r : FixedRegulator) (j : ℕ) (U : Config (Block.period r j)) (p : Bra (Slot (Block.period r j))) :
    exterior (spinSize r.slots (h:=2) (by norm_num)) (backward r j U p) ≤
      exterior (spinSize (Slot (Block.period r j)) (h:=2) (by norm_num)) p
  arbitraryDegree (r : FixedRegulator) (j : ℕ) (U : Config (Block.period r j)) (p : Bra (Slot (Block.period r j))) :
    backward r j U (wick (Block.period r j) (1/2) p) =
      wick r.geometry.n (1/2) (ExteriorAlgebra.map (Block.dilation r j U)ᵀ.vecMulLinear p)
  mean (r : FixedRegulator) (j : ℕ) (U : Config (Block.period r j)) (u : Test (Slot (Block.period r j))) :
    backward r j U (gen u) = gen (u ᵥ* (Block.dilation r j U)ᵀ)
  covariance (r : FixedRegulator) (j : ℕ) (U : Config (Block.period r j)) (u v : Test (Slot (Block.period r j))) :
    backward r j U (gen u * gen v) =
      gen (u ᵥ* (Block.dilation r j U)ᵀ) * gen (v ᵥ* (Block.dilation r j U)ᵀ) +
      ((u ᵥ* (((1/2:ℂ) • (1:Op (Block.period r j)) -
        (1/(2*3^j):ℂ) • ((hierarchical r j U)ᵀ * hierarchical r j U)) * charge)) ⬝ᵥ v) •
        (1:Bra r.slots)
  meanRow (r : FixedRegulator) (j : ℕ) (U : Config (Block.period r j)) (v : Test (Slot (Block.period r j))) :
    len (v ᵥ* (Block.dilation r j U)ᵀ) ≤ (Real.sqrt ((3:ℝ)^j))⁻¹ * len v
  meanProduct (r : FixedRegulator) (j : ℕ) (U : Config (Block.period r j)) {k : ℕ} (f : Fin k → Test (Slot (Block.period r j))) :
    (∏ i, len (f i ᵥ* (Block.dilation r j U)ᵀ)) ≤
      ((Real.sqrt ((3:ℝ)^j))⁻¹)^k * ∏ i, len (f i)
  physical (r : FixedRegulator) (f : r.slots → ℂ) :
    len (r.physicalFieldRow f) =
      Real.sqrt r.spacing * Real.sqrt (r.spacing ^ 4 * ∑ i, ‖f i‖ ^ 2)

end XuGap.Su2Construction.Joint
end
