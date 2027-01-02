import Su2Weighted.Cycles

/-! Exponential locality on every admitted first fiber, the common complex neighborhood and all physical ordered link derivatives. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01

structure LinkLaw : Prop where
  inverse {n : ℕ} (Z : Links n) (e : Link n) (h : (Z e)ᵀ * Z e = 1) :
    (Z e)ᵀ = (Z e)⁻¹
  orthogonal {n : ℕ} (U : Config n) (e : Link n) :
    (actual U e)ᵀ * actual U e = 1
  hop {n : ℕ} [NeZero n] (U : Config n) (μ : Fin 4) : hopLink (actual U) μ = shift U μ
  reverse {n : ℕ} [NeZero n] (U : Config n) (μ : Fin 4) : (shift U μ)ᵀ = star (shift U μ)
  hamiltonian {n : ℕ} [NeZero n] (U : Config n) : wilson (actual U) = wilsonH U
  polarity {n : ℕ} [NeZero n] (P H : Op n) (hn : ‖H‖ ≤ 8) (hs : ‖slack H‖ ≤ 511/512)
    (hd : ‖P-H‖ ≤ 1/1024) :
    ‖polarity P - polarity H‖ ≤ 65600 * ‖P-H‖
  length {n : ℕ} (x : Site n) (u : Site 3) : (route x u).length ≤ 8
  homeCell {n : ℕ} (x : Site n) (u : Site 3) (e : Link (n*3))
    (he : e ∈ route x u) : ((cells n).symm e.1).1 = x
  transport {n : ℕ} (U : Config (n*3)) (x : Site n) (u : Site 3) :
    word (actual U) (route x u) = adMatrix (tree U x u)
  physicalAverage {n : ℕ} (U : Config (n*3)) : avg (actual U) = average U
  lift {n : ℕ} [NeZero n] (U : Config (n*3)) (m : ℝ) : full m (actual U) = lifted U m

structure ConjugationLaw : Prop where
  positive {M : ℝ} (h : 0 ≤ M) : 0 < width M
  real {n : ℕ} [NeZero n] {t M m β : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
      (hM : m ≤ M)
    (ht : 0 ≤ t) (h₁ : t ≤ 1/(100000000000*(1+M))) (hf : Slope t f) :
    ‖weight (slots (coarse f)) (slots f) (average U)‖ ≤ 2 ∧
    ‖weight (slots f) (slots (coarse f)) (average U)ᵀ‖ ≤ 2 ∧
    ∀ A ∈ ({lifted U m, charge * lifted U m} : Set (Op (n*3))),
      ‖weight (slots f) (slots f) A⁻¹‖ ≤ 20000 ∧
      ‖weight (slots f) (slots f) (star A)⁻¹‖ ≤ 20000
  averageSeparation {n : ℕ} [NeZero n] {k : ℕ} {t : ℝ} (U : Config (n*3)) (ht : 0 ≤ t) (hp : t ≤ 1/16384)
    (X : Finset (Site n)) (Y : Finset (Site (n*3))) :
    (Apart k (X.image root) Y → Decay X Y (average U) 2 t k) ∧
    (Apart k Y (X.image root) → Decay Y X (average U)ᵀ 2 t k)
  green {n : ℕ} [NeZero n]
      {k : ℕ}
      {t : ℝ} {m M β : ℝ}
      {U : Config (n*3)}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
      (hM : m ≤ M)
    (ht : 0 ≤ t) (h₁ : t ≤ 1/(100000000000*(1+M)))
    (X Y : Finset (Site (n*3))) (hs : Apart k X Y) :
    ∀ A ∈ ({lifted U m, charge * lifted U m} : Set (Op (n*3))),
      Decay X Y A⁻¹ 20000 t k ∧ Decay X Y (star A)⁻¹ 20000 t k
  chart {n : ℕ} [NeZero n] {t M m β : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      {Z : Links (n*3)}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
      (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) (hz : ‖Z-actual U‖ ≤ width M) :
    IsUnit (weight (slots f) (slots f) (full m Z)) ∧
    ‖weight (slots f) (slots f) (full m Z)⁻¹‖ ≤ 20000 ∧
    ‖weight (slots f) (slots f) (charge * full m Z)⁻¹‖ ≤ 20000
  analytic {n : ℕ} [NeZero n] {β m M : ℝ} {U : Config (n*3)}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    {Z : Links (n*3)} (hz : ‖Z-actual U‖ ≤ width M) :
    AnalyticAt ℂ (full m) Z ∧ AnalyticAt ℂ (fun W => (full m W)⁻¹) Z
  averages {n : ℕ} [NeZero n]
      {t M : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      {Z : Links (n*3)}
      (h : 0 ≤ M)
      (ht : 0 ≤ t)
      (hp : t ≤ width M)
      (hf : Slope t f)
    (hz : ‖Z-actual U‖ ≤ width M) :
    ‖weight (slots (coarse f)) (slots f) (avg Z)‖ ≤ 2 ∧
    ‖weight (slots f) (slots (coarse f)) (avg Z)ᵀ‖ ≤ 2 ∧
    ‖weight (slots f) (slots f) ((avg Z)ᵀ * avg Z) - (average U)ᴴ * average U‖ ≤ 12336 * width M

structure MarkLaw : Prop where
  axis {n : ℕ} (d : Rotation n) (U : Config n) :
    HasDerivAt (fun t => actual (d.path.flow.move t U)) (direction (tangent d) (actual U)) 0
  price {n : ℕ} (R : ℝ) (L : List (Mark n)) :
    loss R L = (2*(L.length+1:ℝ)/R)^L.length * (L.map (fun d => ‖d.2‖)).prod
  path {n : ℕ} (V : Config (n*3)) (x : Site n) (u : Site 3) (s t : Fin 4) (i j : Fin 3)
    (L : List (Rotation (n*3))) (e : Link (n*3)) (hl : e ∈ L.map Rotation.site)
    (he : e ∉ route x u) :
    original L (fun U => average U (x,s,i) (cells n (x,u),t,j)) V = 0
  wilsonLinks {n : ℕ} [NeZero n] {t M : ℝ} (U : Config n) (h : 0 ≤ M) {f : Site n → ℝ}
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) 384 (slots f) (slots f) wilsonH
  diracLinks {n : ℕ} [NeZero n] {t M m β : ℝ} {U : Config n} (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) {f : Site n → ℝ} (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) (15360000 * (1+M)) (slots f) (slots f) (fun V => massive V m)
  averageLinks {n : ℕ} [NeZero n] {t M : ℝ} {f : Site (n*3) → ℝ} (U : Config (n*3)) (h : 0 ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) 49152 (slots (coarse f)) (slots f) average ∧
    Physical U (width M) 49152 (slots f) (slots (coarse f)) (fun V => (average V)ᵀ) ∧
    Physical U (width M) 196608 (slots f) (slots f) (fun V => (average V)ᵀ * average V)
  fineLinks {n : ℕ} [NeZero n] {t M m β : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
      (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) (16000000 * (1+M)) (slots f) (slots f) (fun V => lifted V m) ∧
    Physical U (width M) (6400000000000000 * (1+M)) (slots f) (slots f) (fun V => (lifted V m)⁻¹)
  charged {n : ℕ} [NeZero n] {t M m β : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) (16000000 * (1+M)) (slots f) (slots f) (fun V => charge * lifted V m) ∧
    Physical U (width M) (6400000000000000 * (1+M)) (slots f) (slots f)
      (fun V => (charge * lifted V m)⁻¹)
  adjoints {n : ℕ} [NeZero n] {t M m β : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) :
    Physical U (width M) (6400000000000000 * (1+M)) (slots f) (slots f)
      (fun V => (star (lifted V m))⁻¹) ∧
    Physical U (width M) (6400000000000000 * (1+M)) (slots f) (slots f)
      (fun V => (star (charge * lifted V m))⁻¹)

structure IdealLaw : Prop where
  supported {n : ℕ} [NeZero n] {t : ℝ} {Z W : Links n} {e : Link n} (he : Except e Z W)
    {f : Site n → ℝ} (ht : 0 ≤ t) (hp : t ≤ 1/2) (hf : Slope t f) :
    TraceBound (weight (slots f) (slots f) (wilson Z) - weight (slots f) (slots f) (wilson W))
      (384 * ‖Z-W‖)
  projection {n : ℕ} [NeZero n]
      {t M : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      {Z W : Links (n*3)}
      {e : Link (n*3)}
      (h : 0 ≤ M)
      (ht : 0 ≤ t)
      (hp : t ≤ width M)
      (hf : Slope t f)
    (he : Except e Z W) (hz : ‖Z-actual U‖ ≤ width M) (hw : ‖W-actual U‖ ≤ width M) :
    TraceBound (weight (slots f) (slots f) ((avg Z)ᵀ * avg Z) -
      weight (slots f) (slots f) ((avg W)ᵀ * avg W)) (196608 * ‖Z-W‖)
  liftedDifference {n : ℕ} [NeZero n] {t M m β : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      {Z W : Links (n*3)}
      {e : Link (n*3)}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
      (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) (he : Except e Z W)
    (hz : ‖Z-actual U‖ ≤ width M) (hw : ‖W-actual U‖ ≤ width M) :
    TraceBound (weight (slots f) (slots f) (full m Z) -
      weight (slots f) (slots f) (full m W)) (16000000 * (1+M) * ‖Z-W‖)
  greenDifference {n : ℕ} [NeZero n] {t M m β : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      {Z W : Links (n*3)}
      {e : Link (n*3)}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
      (hM : m ≤ M)
    (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f) (he : Except e Z W)
    (hz : ‖Z-actual U‖ ≤ width M) (hw : ‖W-actual U‖ ≤ width M) :
    TraceBound (weight (slots f) (slots f) (full m Z)⁻¹ -
      weight (slots f) (slots f) (full m W)⁻¹) (6400000000000000 * (1+M) * ‖Z-W‖)
  averageCut {n : ℕ} [NeZero n] {k : ℕ} {t : ℝ} {M : ℝ} (U : Config (n*3)) (h : 0 ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M)
    (X : Finset (Site n)) (Y : Finset (Site (n*3))) :
    (Apart k (X.image root) Y → MarkedDecay U X Y average (width M) 49152 t k) ∧
    (Apart k Y (X.image root) →
      MarkedDecay U Y X (fun V => (average V)ᵀ) (width M) 49152 t k)
  greenCut {n : ℕ} [NeZero n]
      {k : ℕ}
      {t : ℝ} {m M β : ℝ}
      {U : Config (n*3)}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
    (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M)
    (X Y : Finset (Site (n*3))) (hs : Apart k X Y) :
    MarkedDecay U X Y (fun V => (lifted V m)⁻¹) (width M) (6400000000000000*(1+M)) t k ∧
    MarkedDecay U X Y (fun V => (charge * lifted V m)⁻¹) (width M) (6400000000000000*(1+M)) t k
  products {n : ℕ} [NeZero n] {t M m β : ℝ}
      {U : Config (n*3)}
      {f : Site (n*3) → ℝ}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) (hM : m ≤ M) (ht : 0 ≤ t) (hp : t ≤ width M) (hf : Slope t f)
    (P : List (List (Rotation (n*3)))) (hp' : P ≠ []) (hne : ∀ L ∈ P, L ≠ []) :
    TraceBound (weight (slots f) (slots f) (P.map (factor U m)).prod) (P.map (cost M)).prod ∧
    ‖(P.map (factor U m)).prod.trace‖ ≤ (P.map (cost M)).prod

end XuGap.Su2Construction.Weighted
end
