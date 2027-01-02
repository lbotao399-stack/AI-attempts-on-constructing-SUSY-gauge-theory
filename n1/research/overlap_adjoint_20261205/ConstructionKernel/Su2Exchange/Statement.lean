import Su2Exchange.AllFields
import Su2Exchange.GaugeCriterion

/-! Exact coordinates for the physical gauge integral with arbitrary insertions, local energy estimates and a conditional criterion for two-replica decay. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Exchange
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Joint XuGap.Su2Construction.Network XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open SeaRoots Finset
open scoped Classical

structure TreeLaw : Prop where
  tree {n : ℕ} [NeZero n] (V : Config n) :
    MeasurePreserving (retainTree V) (fiberHaar n)
      ((productHaar (Trunk n)).prod (productHaar (Remaining n)))
  reconstruct {n : ℕ} [NeZero n] (V : Config n) (w : Block.Fiber n) :
    restore V (retainTree V w) = rebuild V w
  haar {n : ℕ} [NeZero n] (β : ℝ) (V : Config n) :
    MeasurePreserving (liftRaw V) (weighted (treeMeasure n) (fun q => radialWeight β q.2))
      (hardField V)
  angular (β : ℝ) : MeasurePreserving direction (shellLaw β) gaugeHaar
  inverseChart {n : ℕ} {V : Config n} {z : Remaining n → SU2}
    (h : ∀ e, chordTwo (baseFree V e) (z e) ≤ 1/2) :
    chartField V (fun e => asFour (z e)) = z
  support {n : ℕ} [NeZero n]
      {β : ℝ}
      {V : Config n}
      {z : Remaining n → SU2}
      (h : gaugeDensity β (slice V z) ≠ 0)
      (e : Remaining n) :
    ‖fundamental (baseFree V e) - fundamental (z e)‖ ≤ 3/20
  supportGuard {n : ℕ} [NeZero n] {β : ℝ} {V : Config n} {w : Remaining n → Four} (hw : radialWeight β w ≠ 0)
    (h : gaugeDensity β (slice V (vectorField w)) ≠ 0) :
    boxWeight V w ≠ 0
  choice : ∃ ε, InteriorRadius ε
  protect {n : ℕ} [NeZero n]
      {V : Config n}
      {ε : ℝ}
      {z : Remaining n → SU2}
      {x : Site n}
      {u : Site 3}
      {μ ν : Fin 4}
      (he : InteriorRadius ε)
      (hne : μ ≠ ν)
      (h : GoodFace V z ε x u μ ν) :
    collar 1 / 2 ≤ collar (plaquette (slice V z) (cells n (x,u)) μ ν) ∧
    collar (plaquette (slice V z) (cells n (x,u)) μ ν) ≤ 2 * collar 1
  positiveBall {n : ℕ} [NeZero n] {V : Config n} {ε : ℝ} (he : InteriorRadius ε) (hV : SmallCoarse V ε)
    {w : Remaining n → Four} (hw : ∀ e, ‖w e-asFour (baseFree V e)‖ ≤ ε/8) (β : ℝ) :
    0 < gaugeDensity β (slice V (chartField V w))
  positive {n : ℕ} [NeZero n] {V : Config n} {ε : ℝ} {m : ℝ} (he : InteriorRadius ε) (hV : SmallCoarse V ε)
    (hn : Even n) (hm : 0 ≤ m) (β : ℝ) : 0 < partition β m V

structure GaugeIntegralLaw : Prop where
  integral {n : ℕ} [NeZero n]
      (β : ℝ)
      (V : Config n)
      {F : Config (n*3) → ℂ}
      (hF : Measurable (fun U => (gaugeDensity β U:ℂ) * F U))
    (hI : Integrable (fun w => (gaugeDensity β (rebuild V w):ℂ) * F (rebuild V w)) (fiberHaar n)) :
    Integrable (fun q => (gaugeChartWeight β V q.2:ℂ) * F (liftChart V q)) (treeMeasure n) ∧
    (∫ q, (gaugeChartWeight β V q.2:ℂ) * F (liftChart V q) ∂treeMeasure n) =
      ∫ w, (gaugeDensity β (rebuild V w):ℂ) * F (rebuild V w) ∂fiberHaar n
  normalize {n : ℕ} [NeZero n] (β : ℝ) (V : Config n) (v : Remaining n → Four) :
    gaugeChartWeight β V (translateField V v) =
      prefactor β V v * Real.exp (-(β/4) * exactEnergy V v)
  allFields {n : ℕ} [NeZero n] (β : ℝ) (V : Config n) {F : Config (n*3) → ℂ}
    (hF : Block.Bounded (n*3) (fun U => (gaugeDensity β U:ℂ) * F U)) :
    Integrable (readChart β V F) (treeMeasure n) ∧
    (∫ q, readChart β V F q ∂treeMeasure n) =
      integrateFiber (fun U => (gaugeDensity β U:ℂ) * F U) V
  sources {n : ℕ} [NeZero n] (β m : ℝ) (V : Config n) (k : ℕ)
    {f : Config (n*3) → Fin k → Slot (n*3) → ℂ} (hf : Continuous f)
    {g : Config (n*3) → ℂ} (hg : Block.Bounded (n*3) g) :
    Integrable (readChart β V (fun U => fieldWord U m k (f U) * g U)) (treeMeasure n) ∧
    (∫ q, readChart β V (fun U => fieldWord U m k (f U) * g U) q ∂treeMeasure n) =
      integrateFiber (fun U => (gaugeDensity β U:ℂ) * (fieldWord U m k (f U) * g U)) V
  polynomialSource {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) (f : Ket (Slot n)) :
    f (polynomial e hm β V) =
      ∫ q, readChart β V (fun U => vacuumFactor U m * f (Joint.weight (responseMatrix β m U))) q
        ∂treeMeasure n
  sliceTransfer {n : ℕ} [NeZero n] (he : Even n) (β m : ℝ) (V : Config n) (w : Block.Fiber n) :
    density β m (slice V (flatten V w)) = density β m (rebuild V w) ∧
    responseMatrix β m (slice V (flatten V w)) = responseMatrix β m (rebuild V w)

structure NonlinearLaw : Prop where
  coarse {n : ℕ} (V : Config n) (w : Remaining n → Four) :
    path (slice V (chartField V w)) = V
  average {n : ℕ} (V : Config n) (z : Remaining n → SU2) :
    mean (slice V z) = ((Real.sqrt 3:ℝ):ℂ)⁻¹ • collapse n
  transported {n : ℕ} (V : Config n) (w : Block.Fiber n) :
    mean (rebuild V w) * star (frame (transport (rebuild V w))) =
      ((Real.sqrt 3:ℝ):ℂ)⁻¹ • collapse n
  lip (u : SU2) (x y : Four) :
    ‖fundamental (chartLink u x) - fundamental (chartLink u y)‖ ≤ 8*‖x-y‖
  adjoint (a b : SU2) : ‖adMatrix a - adMatrix b‖ ≤ 3 * chordTwo a b
  fine (a : SU2) {v : Four} (hv : ‖v‖ ≤ 1/2) :
    ‖fundamental (chartLink a (asFour a + v)) - fundamental a - pack (tangentLink a v)‖ ≤
      5/2 * ‖v‖^2
  face {n : ℕ} [NeZero n] (V : Config n) (v : Remaining n → Four) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1/2) (x : Site (n*3)) {μ ν : Fin 4} (hlt : μ < ν)
    (hv : ∀ l : Remaining n, l.val.val ∈ perimeter x μ ν → ‖v l‖ ≤ r) :
    |actionAt (slice V (centeredField V v)) x μ ν -
        2 * ‖1 - plaquette (baseLink V) x μ ν - faceLinear V x μ ν v‖^2| ≤
      (136 * faceSize (baseLink V) x μ ν + 1088*r)*r^2
  cells {n : ℕ} [NeZero n] (V : Config n) (z : Remaining n → SU2) (a : Site n → ℝ)
    (ha : ∀ x, 0 ≤ a x) :
    ∑ e, a (cellOf e) * variationSq V z e ≤
      52488 * ∑ x, a x * cellAction (slice V z) x
  region {n : ℕ} [NeZero n] (V : Config n) (z : Remaining n → SU2) (A : Finset (Site n)) :
    ∑ e ∈ inCells A, variationSq V z e ≤ 52488 * ∑ x ∈ A, cellAction (slice V z) x
  weighted {n : ℕ} [NeZero n] (V : Config n) (v : Remaining n → Four) (a : Site n → ℝ)
    (ha : ∀ x, 0 ≤ a x) :
    ∑ e, a (cellOf e) * ‖v e‖^2 ≤
      52488 * ((∑ e, a (cellOf e) * (normalLink (baseFree V e) (v e))^2) +
        ∑ x, a x * linearCell V v x)
  lower {n : ℕ} [NeZero n] (V : Config n) (v : Remaining n → Four) :
    ∑ e, ‖v e‖^2 ≤ 52488 * stiffness V v
  upper {n : ℕ} [NeZero n] (V : Config n) (v : Remaining n → Four) :
    stiffness V v ≤ 2049 * ∑ e, ‖v e‖^2
  remainder {n : ℕ} [NeZero n]
      {V : Config n}
      {v : Remaining n → Four}
      {r : ℝ}
      {ε : ℝ}
      (hV : SmallCoarse V ε)
      (hv : ∀ l, ‖v l‖ ≤ r)
    (he : 0 ≤ ε) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    |exactEnergy V v - affineEnergy V v| ≤
      (2176*ε + 17409*r) * ∑ e, ‖v e‖^2
  flat {n : ℕ} [NeZero n] {V : Config n} {v : Remaining n → Four} {r : ℝ} (hV : SmallCoarse V 0) (hv : ∀ l, ‖v l‖ ≤ r)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    |exactEnergy V v - stiffness V v| ≤ 17409 * r * ∑ e, ‖v e‖^2

structure ReplicaCriterion : Prop where
  compress {I Y : Type} [Fintype I] [DecidableEq I]
      {u : Y → ℝ}
      {A : I → Finset I} {a t r c : ℝ}
      {W : (I → Y) → ℝ}
      {J : Finset I → (I → Y) → ℝ} [MeasurableSpace Y]
      {μ : Measure (I → Y)}
      (ht : 0 ≤ t)
      (hr : t ≤ r)
      (ha : 0 ≤ a)
      (hu : Measurable u)
    (hW : Measurable W) (hw : ∀ w, 0 ≤ W w)
    (hc : Compress A u a r c W J) (hj : ∀ C w, 0 ≤ J C w)
    (hi : ∀ C, Integrable (J C) μ)
    (hjac : ∀ C, (∫ w, J C w ∂μ) ≤ ∫ w, W w ∂μ)
    (hsmall : ∀ j, penalty a t r c * 2^(A j).card ≤ 1)
    (K : Finset I) :
    Integrable (fun w => Real.exp (t * energy u K w) * W w) μ ∧
    (∫ w, Real.exp (t * energy u K w) * W w ∂μ) ≤
      (Real.exp (t*a)*2)^K.card * ∫ w, W w ∂μ
  parameters {s t D : ℝ} (hs : 0 < s) (ht : 0 < t) (hD : 0 < D) (L : ℝ) :
    ∃ (N : ℕ) (δ M : ℝ), 0 < δ ∧ 0 ≤ M ∧ ∀ J : ℕ,
      4 * smallCoeff s (chartWidth s δ J) (shortLimit N J) * rowCost s D J ≤ 1/4 ∧
      badCost s D (clusterRange N J) *
        (L^2 * Real.exp (-t*(thermalCut s t M N J)^2)) ≤ 1/4
  fullRoot {n : ℕ} [NeZero n] {I E Y : Type} [Fintype I] [DecidableEq I] [Fintype E] [MeasurableSpace Y]
      {γ : Measure Y} [DecidableEq E] [SigmaFinite γ]
      {β m : ℝ}
      {d : Window}
      {V : Config n}
      {c : ℝ}
      {b : E → (I → Y) → ℝ}
      {P : (I → Y) → Remaining n → SU2}
      {p : I → Site (n*3)}
      {u : Y → ℝ}
      {X : E → Finset I}
      {v : E → ℝ}
      {z : Remaining n → SU2} {D' : Free n → I → ℝ} {D g K t L R δ : ℝ} {J N B : ℕ}
      (he : Even n)
      (hm : 0 ≤ m) (hm' : m ≤ 1)
      (hd : Room d 1)
    (hp : 0 < partition β m V) (hD : 0 ≤ D) (ht : 0 < t) (hg : 0 ≤ g) (hK : 0 ≤ K)
    (hr : 0 ≤ R) (hδ : 0 ≤ δ) (hl : 2*(N+J) ≤ B)
    (hpf : 4 * smallCoeff d.rate δ N * rowCost d.rate D J ≤ 1/4)
    (htail : badCost d.rate D B * (L^2 * Real.exp (-t*R^2)) ≤ 1/4)
    (H : GaugeChart γ b P β m V c p u X v z D' D d.rate g K t L R δ J B) (i : Slot n) :
    rootedNorm (d.rate/32) (vertex β m V) i ≤
      rootedCost d.rate (d.rate/8) (d.rate/32) 0 K t L * g^2

end XuGap.Su2Construction.Exchange
end
