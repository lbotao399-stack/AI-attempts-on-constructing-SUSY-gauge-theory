import Su2Quartic.HybridExtension

/-! Exact conditional law, quartic coefficient, physical marginal and estimates on the adjoint-overlap fiber. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Joint XuGap.Su2Construction.Network XuGap.Su2Construction.Schur
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open ActualU1AdmittedPolarityU01 ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open CliffordAlgebra

structure ConditionalLaw : Prop where
  identify {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (U : Config (n*3)) :
    (density β m U:ℂ) = (gaugeDensity β U:ℂ) * vacuumFactor U m
  positive {n : ℕ} [NeZero n] {β m : ℝ} {U : Config (n*3)} (e : Even n) (hm : 0 ≤ m) :
    0 < density β m U ↔ gaugeDensity β U ≠ 0
  continuousDensity (n : ℕ) [NeZero n] (β m : ℝ) :
    Continuous (density (n:=n) β m)
  allOrders {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (f : Ket (Slot n)) :
    f (polynomial e hm β V) =
      integrateFiber (fun U => (density β m U:ℂ) * f (Joint.weight (responseMatrix β m U))) V
  original {m : ℝ} (r : FixedRegulator) (hm : 0 ≤ m) (V : r.gaugeConfig)
    (p : Bra r.slots) :
    (imageVacuum r m).read V p =
      ordered (0:Op r.geometry.n) (p * polynomial r.geometry.even hm r.beta V)
  constantTerm {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    reading n [] (polynomial e hm β V) = (partition β m V:ℂ)
  continuousPartition (n : ℕ) [NeZero n] (β m : ℝ) :
    Continuous (partition (n:=n) β m)
  positivePartition {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    0 < partition β m V ↔ ∃ w, gaugeDensity β (rebuild V w) ≠ 0
  zero {n : ℕ} [NeZero n] {β m : ℝ} {V : Config n} (e : Even n) (hm : 0 ≤ m) (hz : partition β m V = 0) :
    polynomial e hm β V = 0

structure ConnectedLaw : Prop where
  skew {n : ℕ} [NeZero n] (β m : ℝ) (U : Config (n*3)) :
    (responseMatrix β m U)ᵀ = -responseMatrix β m U
  meanSkew {n : ℕ} [NeZero n] (β m : ℝ) (V : Config n) :
    (quadratic β m V)ᵀ = -quadratic β m V
  remove {n : ℕ} (A B : Op n) :
    Joint.weight (-B) * Joint.weight A = Joint.weight (A-B)
  center {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n)
    (f : Ket (Slot n)) :
    f (connected e hm β V) =
      expectation β m V (fun U => f (Joint.weight (responseMatrix β m U - quadratic β m V)))
  restore {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    Joint.weight (quadratic β m V) * connected e hm β V = normalized e hm β V
  unitBody {n : ℕ} [NeZero n] {β m : ℝ} {V : Config n} (e : Even n) (hm : 0 ≤ m) (hp : 0 < partition β m V) :
    reading n [] (normalized e hm β V) = 1 ∧
    reading n [] (connected e hm β V) = 1
  mean {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j : Slot n) :
    reading n [i,j] (normalized e hm β V) = quadratic β m V i j
  cancel {n : ℕ} [NeZero n]
      {β m : ℝ}
      {V : Config n}
      (e : Even n)
      (hm : 0 ≤ m)
      (hp : 0 < partition β m V)
      (i j : Slot n) :
    reading n [i,j] (connected e hm β V) = 0
  originalFourth {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j k r : Slot n) :
    reading n [i,j,k,r] (polynomial e hm β V) =
      integrateFiber (fun U => (density β m U:ℂ) * pairing4 (responseMatrix β m U) i j k r) V
  normalizedFourth {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j k r : Slot n) :
    reading n [i,j,k,r] (normalized e hm β V) =
      expectation β m V (fun U => pairing4 (responseMatrix β m U) i j k r)
  centeredFourth {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j k r : Slot n) :
    reading n [i,j,k,r] (connected e hm β V) =
      expectation β m V (fun U => pairing4 (responseMatrix β m U - quadratic β m V) i j k r)
  covariance {n : ℕ} [NeZero n] {β m : ℝ} {V : Config n} (e : Even n) (hm : 0 ≤ m) (hp : 0 < partition β m V)
    (i j k r : Slot n) :
    reading n [i,j,k,r] (connected e hm β V) = vertex β m V i j k r
  pairings {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (i j k r : Slot n) :
    reading n [i,j,k,r] (normalized e hm β V) =
      pairing4 (quadratic β m V) i j k r + vertex β m V i j k r
  collisions {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n)
    (i j k r : Slot n) (he : i = j ∨ i = k ∨ i = r ∨ j = k ∨ j = r ∨ k = r) :
    reading n [i,j,k,r] (polynomial e hm β V) = 0 ∧
    reading n [i,j,k,r] (normalized e hm β V) = 0 ∧
    reading n [i,j,k,r] (connected e hm β V) = 0 ∧ vertex β m V i j k r = 0
  full {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    polynomial e hm β V = (partition β m V:ℂ) •
      (Joint.weight (quadratic β m V) * connected e hm β V)
  allTests {m : ℝ} (r : FixedRegulator) (hm : 0 ≤ m) (V : r.gaugeConfig)
    (p : Bra r.slots) :
    (imageVacuum r m).read V p = (partition r.beta m V:ℂ) *
      ordered (0:Op r.geometry.n)
        (p * (Joint.weight (quadratic r.beta m V) * connected r.geometry.even hm r.beta V))

structure PhysicalLaw : Prop where
  test {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (U : Config (n*3)) (p : Bra (Slot n)) :
    (gaugeDensity β U:ℂ) * fieldKet U m (pull (mean U) (1/3) p) =
      (density β m U:ℂ) * ordered (responseMatrix β m U) p
  unlifted {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (U : Config (n*3)) :
    (density β m U:ℂ) *
      pfaffianOrdered (slotCount n) (orderedMatrix (responseMatrix β m U)) =
      (gaugeDensity β U:ℂ) * vacuum U m
  retained {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    ordered (0:Op n) (polynomial e hm β V) =
      integrateFiber (fun U => (gaugeDensity β U:ℂ) * vacuum U m) V
  ratio {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    integrateFiber (fun U => (gaugeDensity β U:ℂ) * vacuum U m) V =
    (partition β m V:ℂ) * expectation β m V
      (fun U => pfaffianOrdered (slotCount n) (orderedMatrix (responseMatrix β m U)))
  center {n : ℕ} [NeZero n] {β m : ℝ} {V : Config n} {f g : Config (n*3) → ℂ} (hp : 0 < partition β m V)
    (hf : Block.Bounded (n*3) f) (hg : Block.Bounded (n*3) g) :
    expectation β m V (fun U => (f U - expectation β m V f) * (g U - expectation β m V g)) =
      expectation β m V (fun U => f U * g U) - expectation β m V f * expectation β m V g
  replicas {n : ℕ} [NeZero n] {β m : ℝ} {V : Config n} (hm : 0 ≤ m) (hp : 0 < partition β m V) (i j k r : Slot n) :
    expectation β m V (fun U => expectation β m V (fun W =>
      (responseMatrix β m U i j - responseMatrix β m W i j) *
      (responseMatrix β m U k r - responseMatrix β m W k r))) =
      2 * pairCov β m V i j k r

structure RowLaw : Prop where
  mean {n : ℕ} [NeZero n] {m M : ℝ} {d : Window} (e : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (β : ℝ) (V : Config n) (i : Slot n) :
    (∑ j, ‖quadratic β m V i j‖ * Real.exp (d.rate * distance i j)) ≤ reducedCost d.rate
  both {n : ℕ} [NeZero n] {m M : ℝ} {d : Window} (e : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (β : ℝ) (V : Config n) (i k : Slot n) :
    (∑ j, ∑ r, ‖pairCov β m V i j k r‖ * spans d.rate i j k r) ≤
      2 * reducedCost d.rate ^ 2
  finiteVolume {n : ℕ} [NeZero n] {m M : ℝ} {d : Window} (e : Even n) (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M)
    (β : ℝ) (V : Config n) (i : Slot n) :
    rootedNorm d.rate (Quartic.vertex β m V) i ≤
    6 * reducedCost d.rate ^ 2 * ∑ k, Real.exp (2*d.rate*distance i k)
  fromRows {n : ℕ} [NeZero n] {β m : ℝ} {V : Config n} {s t C : ℝ} (hs : 0 ≤ s) (ht : 2*s < t) (hc : 0 ≤ C)
    (i : Slot n)
    (h : ∀ k, (∑ j, ∑ r, ‖pairCov β m V i j k r‖ * spans s i j k r) ≤
      C * Real.exp (-t * distance i k)) :
    rootedNorm s (Quartic.vertex β m V) i ≤
      3 * C * slotCost (t - 2*s)
  fromEntries {n : ℕ} [NeZero n] {β m : ℝ} {V : Config n} {a s t C : ℝ} (hs : 0 ≤ s) (ha : s < a) (ht : 2*s < t) (hc : 0 ≤ C)
    (i : Slot n) (h : ∀ j k r, ‖pairCov β m V i j k r‖ ≤
      C * Real.exp (-t * distance i k - a * distance i j - a * distance k r)) :
    rootedNorm s (Quartic.vertex β m V) i ≤
      3 * (C * slotCost (a-s)^2) * slotCost (t-2*s)
  fromReplicas {n : ℕ} [NeZero n] {β m : ℝ} {V : Config n} {s C : ℝ} (hs : 0 < s) (hc : 0 ≤ C)
    (hm : 0 ≤ m) (hp : 0 < partition β m V) (i : Slot n)
    (h : ∀ j k r, ‖expectation β m V (fun U => expectation β m V (fun W =>
      (responseMatrix β m U i j - responseMatrix β m W i j) *
      (responseMatrix β m U k r - responseMatrix β m W k r)))‖ ≤
      2 * C * Real.exp (-3*s * (distance i k + distance i j + distance k r))) :
    rootedNorm s (Quartic.vertex β m V) i ≤ 3 * (C * slotCost (2*s)^2) * slotCost s

structure DifferenceLaw : Prop where
  sign {n : ℕ} [NeZero n] {A B : Op n} (f g : Slot n → ℝ) (ha : ‖slack A‖ ≤ 1023/1024)
    (hb : ‖slack B‖ ≤ 1023/1024)
    (hx : ‖Weighted.weight f f A‖ ≤ 9 ∧ ‖Weighted.weight f f (slack A)‖ ≤ 1023/1024)
    (hy : ‖Weighted.weight g g B‖ ≤ 9 ∧ ‖Weighted.weight g g (slack B)‖ ≤ 1023/1024) :
    ‖Weighted.weight f g (polarity A - polarity B)‖ ≤ 41536 * ‖Weighted.weight f g (A-B)‖
  mass {n : ℕ}
      {β : ℝ}
      {d : Window} [NeZero n]
      {U W : Config n}
      {f g : Site n → ℝ}
      (hU : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hW : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (m : ℝ) (hu : 2*d.rate ≤ 1/16384) (hf : Slope (2*d.rate) f) (hg : Slope (2*d.rate) g) :
    ‖Weighted.weight (slots f) (slots g) (massive U m - massive W m)‖ ≤
      massCost (2*d.rate) m * change f g (actual U) (actual W)
  twoEnds {n : ℕ} {β m M : ℝ} {d : Window} [NeZero n] {U W : Config (n*3)} (hU : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hW : W ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) (i j : Slot n) :
    ‖reduced (majoranaMatrix U m) (mean U) i j - reduced (majoranaMatrix W m) (mean W) i j‖ ≤
    schurCost (2*d.rate) m * ∑ e : Link (n*3),
      Real.exp (-(2*d.rate) * (linkDistance i e + linkDistance j e)) *
        ‖actual U e - actual W e‖
  response {n : ℕ} {β m M : ℝ}
      {d : Window} [NeZero n]
      {U W : Config (n*3)}
      (hU : gaugeDensity β U ≠ 0)
      (hW : gaugeDensity β W ≠ 0)
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) (i j : Slot n) :
    ‖responseMatrix β m U i j - responseMatrix β m W i j‖ ≤
    schurCost (2*d.rate) m * Real.exp (-d.rate * distance i j) *
      ∑ e : Link (n*3), Real.exp (-d.rate * linkDistance i e) * ‖actual U e - actual W e‖
  solvedLink {n : ℕ} (V : Config n) (w w' : Block.Fiber n) (e : Link n) :
    ‖actual (rebuild V w) (solved e) - actual (rebuild V w') (solved e)‖ ≤
      ‖adMatrix (w (Block.first e)) - adMatrix (w' (Block.first e))‖ +
      ‖adMatrix (w (Block.second e)) - adMatrix (w' (Block.second e))‖
  separation {n : ℕ} [NeZero n] (e : Link n) (j : Fin 3) :
    Network.length (solved e).1 (piece e j).1 ≤ 2
  fiber {n : ℕ} {β m M : ℝ}
      {d : Window} [NeZero n]
      {V : Config n} {w w' : Block.Fiber n}
      (h : gaugeDensity β (rebuild V w) ≠ 0)
    (h' : gaugeDensity β (rebuild V w') ≠ 0)
    (hm : 0 ≤ m) (hM : m ≤ M) (hd : Room d M) (i j : Slot n) :
    ‖responseMatrix β m (rebuild V w) i j - responseMatrix β m (rebuild V w') i j‖ ≤
      fiberCost d.rate m * Real.exp (-d.rate * distance i j) * ∑ e, chord d.rate i w w' e
  extension {n : ℕ} {β m M : ℝ}
      {d : Window} [NeZero n]
      {V : Config n}
      (e : Even n)
      (hm : 0 ≤ m)
      (hM : m ≤ M)
      (hd : Room d M)
    (hp : 0 < partition β m V) (i j : Slot n) :
    ∃ G : Block.Fiber n → ℂ, Continuous G ∧
      (∀ w, gaugeDensity β (rebuild V w) ≠ 0 → G w = responseMatrix β m (rebuild V w) i j) ∧
      ∀ w v, ‖G w - G v‖ ≤ 2 * displacement d.rate m i j w v

end XuGap.Su2Construction.Quartic
end
