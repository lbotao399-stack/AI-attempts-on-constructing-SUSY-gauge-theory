import Su2Schur.Together

/-! The source polynomial, its kernel estimates and its identity with the original law over each coarse field. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Joint XuGap.Su2Construction.Network
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open CliffordAlgebra

structure GrassmannLaw : Prop where
  complete {n l : ℕ} [NeZero l] [NeZero n]
      (D : Op l)
      (J : Matrix (Slot n) (Slot l) ℂ)
      (hd : Dᵀ = -D)
      (e : Even n)
      (ha : IsUnit (augmented D J))
      (q : Bra (Slot l))
    (p : Bra (Slot n)) :
    ordered D (pull J (1/3) p * q) =
      factor D J * ordered (reduced D J) (p * insertions D J hd q)
  pair {n l : ℕ} {H : Op l} (hh : Hᵀ = -H) (M : Matrix (Slot l) (Slot n) ℂ)
    (u v : Test (Slot l)) :
    source hh M (gen u * gen v) =
      gen (u ᵥ* M) * gen (v ᵥ* M) - ((u ᵥ* H) ⬝ᵥ v) • (1 : Bra (Slot n))
  physical {n : ℕ} [NeZero n]
      {β m : ℝ}
      {U : Config (n*3)}
      (e : Even n)
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
    (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    fieldKet U m (pull (mean U) (1/3) p * q) =
      vacuumFactor U m * ordered (0:Op n) (p * imagePolynomial h m q)
  zeroWeight {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m)
    (β : ℝ) (U : Config (n*3)) (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    (gaugeDensity β U:ℂ) * fieldKet U m (pull (mean U) (1/3) p * q) =
      ordered (0:Op n) (p * gaugeImage β m U q)
  fiber {m : ℝ} (r : FixedRegulator) (hm : 0 ≤ m) (P : SourcePolynomial (fineRegulator r))
    {μ : ℝ} (hp : finiteTest (fineRegulator r) μ P) (V : r.gaugeConfig) (p : Bra r.slots) :
    (imageDensity r m P hp).read V p =
      ∫ w, ordered (0:Op r.geometry.n) (p * gaugeImage r.beta m (rebuild V w) (P (rebuild V w)))
        ∂fiberHaar r.geometry.n
  word {n : ℕ} [NeZero n]
      {β m : ℝ}
      {U : Config (n*3)}
      (e : Even n)
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
    {k : ℕ} (f : Fin k → Test (Slot (n*3))) :
    vacuumFactor U m * ordered (0:Op n) (imagePolynomial h m (blade f)) =
      fieldWord U m k f

structure ModeLaw : Prop where
  forwardMap {n l : ℕ}
      (D : Op l)
      (J : Matrix (Slot n) (Slot l) ℂ)
      (ha : IsUnit (augmented D J))
      (v : Test (Slot l))
      (hv : D *ᵥ v = 0) :
    response D J *ᵥ (J *ᵥ v) = v ∧ reduced D J *ᵥ (J *ᵥ v) = 0
  inverseMap {n l : ℕ}
      (D : Op l)
      (J : Matrix (Slot n) (Slot l) ℂ)
      (ha : IsUnit (augmented D J))
      (v : Test (Slot n))
      (hv : reduced D J *ᵥ v = 0) :
    J *ᵥ (response D J *ᵥ v) = v ∧ D *ᵥ (response D J *ᵥ v) = 0
  nullityEq {n : ℕ} [NeZero n] {β m : ℝ} {U : Config (n*3)} (hg : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    Module.finrank ℂ (LinearMap.ker (majoranaMatrix U m).mulVecLin) =
    Module.finrank ℂ (LinearMap.ker (reduced (majoranaMatrix U m) (mean U)).mulVecLin)
  lift {n : ℕ} [NeZero n] (U : Config (n*3)) (m : ℝ) :
    augmented (majoranaMatrix U m) (mean U) = charge * lifted U m
  responseFormula {n : ℕ} [NeZero n] {β m : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    response (majoranaMatrix U m) (mean U) =
      ((Real.sqrt 3:ℝ):ℂ) • ((lifted U m)⁻¹ * (average U)ᵀ)
  quadratic {n : ℕ} [NeZero n] {β m : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    reduced (majoranaMatrix U m) (mean U) =
      precision n * (1 - average U * (lifted U m)⁻¹ * (average U)ᵀ)

structure CoefficientLaw : Prop where
  auxiliary {n : ℕ} [NeZero n] {β m : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    IsUnit (augmented (majoranaMatrix U m) (mean U)) ∧
    ‖(augmented (majoranaMatrix U m) (mean U))⁻¹‖ ≤ 10000
  sourceNorm {n : ℕ} [NeZero n] {β m : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    ‖response (majoranaMatrix U m) (mean U)‖ ≤ Real.sqrt 3 * 10000
  coarseNorm {n : ℕ} [NeZero n] {β m : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) :
    ‖reduced (majoranaMatrix U m) (mean U)‖ ≤ 30003
  orderedWord {n : ℕ} [NeZero n] {β m h : ℝ}
      {U : Config (n*3)}
      {k : ℕ}
      (hg : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
    (hh : 0 < h) (f : Fin k → Test (Slot (n*3))) :
    exterior (spinSize (Slot n) hh) (monomials hg m (blade f)) ≤
      (100 + h * (Real.sqrt 3 * 10000))^k * ∏ i, len (f i)
  tags {n : ℕ} [NeZero n]
      {β m : ℝ}
      {U : Config (n*3)}
      {k : ℕ}
      {I : Type} [DecidableEq I]
      (hg : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (m : ℝ)
    (f : I → Test (Slot (n*3))) (L : List I) (hl : L.Nodup) (q : Fin k → I)
    (hq : ∀ j, q j ∈ L) (p : Bra (Slot (n*3))) :
    imagePolynomial hg m (Joint.coefficient (Slot (n*3)) (List.ofFn q) (supplied f L p)) =
      ((-1:ℂ)^(k*(k-1)/2)) • imagePolynomial hg m (blade (f ∘ q) * p)
  allOrders {n : ℕ} [NeZero n] {β m h : ℝ}
      {U : Config (n*3)}
      {I : Type} [Fintype I]
      (hg : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
    (hh : 0 < h) (f : I → Test (Slot (n*3))) (u : I → ℝ) (hp : ∀ i, 0 ≤ u i)
    (o : ∀ s : Finset I, Fin s.card ≃ ↥s) :
    (∑ s ∈ Finset.univ.powerset, (∏ i ∈ s, u i) *
       exterior (spinSize (Slot n) hh)
         (imagePolynomial hg m (blade (fun j => f (o s j))))) ≤
    Real.exp ((100 + h * (Real.sqrt 3 * 10000)) * (∑ i, u i * len (f i)) +
      6 * (n:ℝ)^4 * h^2 * 30003)

structure KernelLaw : Prop where
  minimum {n : ℕ} (x y : Site n) (L : List (Label n)) :
    ∃ w : List (Label n), (∀ a, a ∈ w ↔ a ∈ L) ∧ walk x w y = route x y L
  charged {n : ℕ} [NeZero n] (x y : Site n) (L : List (Label n)) :
    Network.length x y ≤ route x y L ∧
    ∀ a ∈ L, Network.length a.1.1 x ≤ route x y L
  order {r b : ℝ} {f : ℕ → ℝ} (h : Budget r b f) (hr : 0 < r) (k : ℕ) : f k ≤ b/r^k
  tail {r b : ℝ} {f : ℕ → ℝ} (h : Budget r b f) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (hs : t ≤ r) (k : ℕ) :
    Summable (fun j => f (j+k) * t^(j+k)) ∧
    (∑' j, f (j+k) * t^(j+k)) ≤ b * (t/r)^k
  skew {n : ℕ} [NeZero n] {β m M : ℝ}
      {U : Config (n*3)}
      {d : Window}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
    (hM : m ≤ M) (hd : Room d M) {u : Chart (n*3)} (hu : Inside d.radius u) :
    (covariance m (move U u))ᵀ = -covariance m (move U u) ∧
    (chartResponse m (move U u))ᵀ =
      precision n * chartMean (move U u) * covariance m (move U u) ∧
    (chartReduced m (move U u))ᵀ = -chartReduced m (move U u)
  values {n : ℕ} [NeZero n] (U : Config (n*3)) (m : ℝ) :
    covariance m (actual U) = (augmented (majoranaMatrix U m) (mean U))⁻¹ ∧
    chartResponse m (actual U) = response (majoranaMatrix U m) (mean U) ∧
    chartReduced m (actual U) = reduced (majoranaMatrix U m) (mean U)
  full {n : ℕ} [NeZero n] {β m M : ℝ}
      {U : Config (n*3)}
      {d : Window}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
    (hM : m ≤ M) (hd : Room d M) :
    Nonempty (Expansion d (logarithm U m)
      (Fintype.card (Slot (n*3)) * budget d M) (slotCost (d.rate/2) * budget d M)) ∧
    BothOrders d point point (fun u => covariance m (move U u)) (covarianceCost d.rate) ∧
    BothOrders d point Network.root (fun u => chartResponse m (move U u)) (responseCost d.rate) ∧
    BothOrders d Network.root Network.root (fun u => chartReduced m (move U u)) (reducedCost d.rate)

structure OutputChartLaw : Prop where
  opNorm {n : ℕ} [NeZero n] {β m M : ℝ}
      {U : Config (n*3)}
      {d : Window}
      {u : Chart (n*3)}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
    (hM : m ≤ M) (hd : Room d M) (hu : Inside d.radius u) :
    ‖covariance m (move U u)‖ ≤ 20000 ∧ ‖chartResponse m (move U u)‖ ≤ 120000 ∧
    ‖chartReduced m (move U u)‖ ≤ 720003
  allOrders {n : ℕ} [NeZero n] {β m M h : ℝ}
      {U : Config (n*3)}
      {d : Window}
      {u : Chart (n*3)}
      {I : Type} [Fintype I]
      (hg : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
    (hM : m ≤ M) (hd : Room d M) (hu : Inside d.radius u)
    (hh : 0 < h) (f : I → Test (Slot (n*3))) (v : I → ℝ) (hp : ∀ i, 0 ≤ v i)
    (o : ∀ s : Finset I, Fin s.card ≃ ↥s) :
    (∑ s ∈ Finset.univ.powerset, (∏ i ∈ s, v i) *
       exterior (spinSize (Slot n) hh)
         (complexImage m (move U u) (complex_skew hg hm hM hd hu).2.2
            (blade (fun j => f (o s j))))) ≤
    Real.exp ((Real.sqrt 20000 + h * 120000) * (∑ i, v i * len (f i)) +
      6 * (n:ℝ)^4 * h^2 * 720003)
  polynomial {n : ℕ} [NeZero n] {β m : ℝ} {U : Config (n*3)} (hg : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ)
    (hs : (covariance m (actual U))ᵀ = -covariance m (actual U)) (q : Bra (Slot (n*3))) :
    complexImage m (actual U) hs q = imagePolynomial hg m q
  original {n : ℕ} [NeZero n] {β m M : ℝ}
      {U : Config (n*3)}
      {d : Window}
      (e : Even n)
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (t : Label (n*3) → ℝ) (ha : moveSU2 U t ∈ closure {V | gaugeDensity β V ≠ 0})
    (ht : Inside d.radius (fun a => (t a:ℂ))) (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    fieldKet (moveSU2 U t) m (pull (mean (moveSU2 U t)) (1/3) p * q) =
      (vacuumFactor U m * Complex.exp (∑' k, homogeneous (logarithm U m) k (fun a => t a))) *
        ordered (0:Op n) (p * complexImage m (move U fun a => t a)
          (complex_skew h hm hM hd ht).2.2 q)

end XuGap.Su2Construction.Schur
end
