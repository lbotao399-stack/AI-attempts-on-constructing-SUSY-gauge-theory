import Su2Block.Physical

/-! Exact Haar and Majorana blocking on the entire physical image. The ket is tested on every exterior degree, including mixed tests and gauge events. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

open SeaRoots CliffordAlgebra

structure HaarBlock : Prop where
  spacing (r : FixedRegulator) :
    (fineRegulator r).geometry.n = r.geometry.n * 3 ∧
    (fineRegulator r).spacing * 3 = r.spacing ∧ (fineRegulator r).beta = r.beta ∧
    ((fineRegulator r).geometry.n:ℝ) * (fineRegulator r).spacing =
      (r.geometry.n:ℝ) * r.spacing
  pieces {n : ℕ} {e e' : Link n} {i j : Fin 3} :
    piece e i = piece e' j ↔ e = e' ∧ i = j
  inside {n : ℕ} [NeZero n] (e : Link n) (i j : Fin 3) (h : i.val+1 = j.val) :
    advance (piece e i).1 e.2 = (piece e j).1
  finalPiece {n : ℕ} [NeZero n] (e : Link n) :
    advance (piece e 2).1 e.2 = cells n (advance e.1 e.2,0)
  spin {n : ℕ} (e : Link n) :
    spinSeam (piece e 0).1 e.2 * spinSeam (piece e 1).1 e.2 * spinSeam (piece e 2).1 e.2 =
      spinSeam e.1 e.2
  freeCount (n : ℕ) :
    Fintype.card (Free n) = 320 * Fintype.card (Site n)
  solvedLink {n : ℕ} (V : Config n) (w : Fiber n) (e : Link n) :
    rebuild V w (piece e 2) = (w (first e) * w (second e))⁻¹ * V e
  freeLinks {n : ℕ} (V : Config n) (w : Fiber n) (i : Free n) : rebuild V w i.val = w i
  inverse {n : ℕ} (V : Config n) (w : Fiber n) : path (rebuild V w) = V
  surjective (n : ℕ) : Function.Surjective (path (n:=n))
  preserves (n : ℕ) :
    MeasurePreserving (coordinates n) (linkMeasure (n*3)) ((fiberHaar n).prod (linkMeasure n))
  rebuilds (n : ℕ) : MeasurePreserving (coordinates n).symm
    ((fiberHaar n).prod (linkMeasure n)) (linkMeasure (n*3))
  continuous (n : ℕ) : Continuous (coordinates n).symm
  integral {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Config (n*3) → E} (h : Integrable F (linkMeasure (n*3))) :
    Integrable (integrateFiber F) (linkMeasure n) ∧
    (∫ V, integrateFiber F V ∂linkMeasure n) = ∫ U, F U ∂linkMeasure (n*3)
  fiberBound {n : ℕ} {F : Config (n*3) → ℂ} (hf : Bounded (n*3) F) :
    Bounded n (integrateFiber F)
  pathGauge {n : ℕ} [NeZero n] (g : Frames (n*3)) (U : Config (n*3)) :
    path (SeaRoots.gauge g U) = SeaRoots.gauge (roots g) (path U)

structure AverageLaw : Prop where
  internal {n : ℕ} [NeZero n] (x : Site n) {μ : Fin 4} {v : Fin 3 → Site 3} (hv : segment μ v)
    (i j : Fin 3) (hi : i.val+1 = j.val) :
    advance (cells n (x,v i)) μ = cells n (x,v j) ∧
    spinSeam (cells n (x,v i)) μ = 1
  parallel {n : ℕ} [NeZero n] (g : Frames (n*3)) (U : Config (n*3)) (x : Site n) (u : Site 3) :
    tree (SeaRoots.gauge g U) x u =
      roots g x * tree U x u * (g (cells n (x,u)))⁻¹
  entry {n : ℕ} (U : Config (n*3)) (x y : Site n) (u : Site 3)
    (s t : Fin 4) (i j : Fin 3) :
    average U (x,s,i) (cells n (y,u),t,j) =
      if x = y ∧ s = t then (1/9:ℂ) * (adjColor (tree U y u) i j : ℂ) else 0
  realMatrix {n : ℕ} (U : Config (n*3)) : (average U)ᴴ = (average U)ᵀ
  coisometry {n : ℕ} (U : Config (n*3)) : average U * (average U)ᴴ = 1
  chargeForm {n : ℕ} (U : Config (n*3)) :
    average U * (charge (n:=n*3))⁻¹ * (average U)ᵀ = (charge (n:=n))⁻¹
  chiral {n : ℕ} (U : Config (n*3)) :
    average U * chir (n:=n*3) = chir (n:=n) * average U
  physical {n : ℕ} (U : Config (n*3)) (x : Site n) (u : Site 3)
    (s : Fin 4) (i j : Fin 3) (a : ℝ) :
    ((a * Real.sqrt a : ℝ):ℂ) * mean U (x,s,i) (cells n (x,u),s,j) =
      (((3*a)*Real.sqrt (3*a) : ℝ):ℂ) / 81 * (adjColor (tree U x u) i j : ℂ)
  transported {n : ℕ} [NeZero n] (g : Frames (n*3)) (U : Config (n*3)) :
    mean (SeaRoots.gauge g U) * frame g = frame (roots g) * mean U
  contact {n : ℕ} (U : Config (n*3)) :
    mean U * (charge (n:=n*3))⁻¹ * (mean U)ᵀ =
      (1/3:ℂ) • (charge (n:=n))⁻¹

structure MajoranaBlock : Prop where
  precision {n : ℕ} [NeZero n] (e : Even n) {s : ℝ} (hs : 0 < s) :
    pfaffianOrdered (slotCount n) (orderedMatrix ((s:ℂ) • charge (n:=n))) =
      (s:ℂ)^(6*n^4)
  moment {n : ℕ} [NeZero n] {k : ℕ} (s : ℝ) (f : Fin k → Test (Slot n)) :
    gaussian n s (blade f) =
      orderedWord (slotCount n) k (orderedMatrix ((s:ℂ) • charge (n:=n))) (orderRows f)
  normalized {n : ℕ} [NeZero n] {s : ℝ} (e : Even n) (hs : 0 < s) :
    ((s:ℂ)⁻¹)^(6*n^4) * gaussian n s 1 = 1
  pair {n : ℕ} [NeZero n] {s : ℝ} (e : Even n) (hs : 0 < s) (u v : Test (Slot n)) :
    ((s:ℂ)⁻¹)^(6*n^4) * gaussian n s (gen u * gen v) =
      (s:ℂ)⁻¹ * contactForm n u v
  centered {n : ℕ} [NeZero n] {s : ℝ} (e : Even n) (hs : 0 < s) (p : Bra (Slot n)) :
    ((s:ℂ)⁻¹)^(6*n^4) * gaussian n s p = empty n (wick n (-(s:ℂ)⁻¹) p)
  spectators {n m : ℕ} [NeZero n] (e : Even n) {s : ℝ} (hs : 0 < s)
    (p : Bra (Slot n)) (q : Bra (Slot m)) :
    integrateNoise n m (s:ℂ)⁻¹
      (ExteriorAlgebra.map (jointRow 0) p * ExteriorAlgebra.map (includeFine n m) q) =
      (((s:ℂ)⁻¹)^(6*n^4) * gaussian n s p) • q
  translate {n m : ℕ} (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ) (p : Bra (Slot n)) (q : Bra (Slot m)) :
    integrateNoise n m c (ExteriorAlgebra.map (jointRow M.vecMulLinear) p *
      ExteriorAlgebra.map (includeFine n m) q) = pull M c p * q
  unit {n : ℕ} (U : Config (n*3)) (q : Bra (Slot (n*3))) :
    integrateNoise n (n*3) (1/3)
      (ExteriorAlgebra.map (jointRow (mean U).vecMulLinear) 1 *
        ExteriorAlgebra.map (includeFine n (n*3)) q) = q
  rule {n m : ℕ} (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ) (u : Test (Slot n))
    (p : Bra (Slot n)) :
    pull M c (gen u * p) = gen (u ᵥ* M) * pull M c p +
      c • pull M c (contractLeft (contactForm n u) p)
  unique {n m : ℕ} (M : Matrix (Slot n) (Slot m) ℂ) (c : ℂ)
    (L : Bra (Slot n) →ₗ[ℂ] Bra (Slot m)) (h : L 1 = 1)
    (hr : ∀ u p, L (gen u * p) =
      gen (u ᵥ* M) * L p + c • L (contractLeft (contactForm n u) p)) :
    L = pull M c

structure ImageLaw : Prop where
  separation {n : ℕ} (D E : Density n)
    (h : ∀ V k (f : Fin k → Test (Slot n)), D.read V (blade f) = E.read V (blade f)) :
    D = E
  word {I : Type} {k n : ℕ} [Fintype I] (f : Config n → Fin k → Test I)
    (hf : ∀ i j, Bounded n (fun U => f U i j)) :
    Observable n I (fun U => blade (f U))
  factor {n : ℕ} (D : Density (n*3)) (V : Config n) (p : Bra (Slot n)) :
    (block D).read V p = ∫ w, D.read (rebuild V w) (pull (mean (rebuild V w)) (1/3) p)
      ∂fiberHaar n
  unnormalized {n : ℕ} (D : Density (n*3)) : total (block D) = total D
  marked {n : ℕ} (D : Density (n*3)) {P : Config n → Bra (Slot n)} (h : Observable n (Slot n) P) :
    (∫ V, (block D).read V (P V) ∂linkMeasure n) =
      ∫ U, D.read U (pull (mean U) (1/3) (P (path U))) ∂linkMeasure (n*3)
  event {n : ℕ} (A : Density (n*3)) {S : Set (Config (n*3))} (hs : MeasurableSet S)
    {P : Config n → Bra (Slot n)} (h : Observable n (Slot n) P) :
    (∫ V, (block (restrict A hs)).read V (P V) ∂linkMeasure n) =
      ∫ U in S, A.read U (pull (mean U) (1/3) (P (path U))) ∂linkMeasure (n*3)
  original (r : FixedRegulator) (m : ℝ) (P : SourcePolynomial (fineRegulator r)) {μ : ℝ}
    (h : finiteTest (fineRegulator r) μ P) (V : r.gaugeConfig) (p : Bra r.slots) :
    (imageDensity r m P h).read V p =
    ∫ w, let U := rebuild V w
         (gaugeDensity r.beta U:ℂ) * fieldKet U m
           (integrateNoise r.geometry.n (r.geometry.n*3) (1/3)
             (ExteriorAlgebra.map (jointRow (mean U).vecMulLinear) p *
               ExteriorAlgebra.map (includeFine r.geometry.n (r.geometry.n*3)) (P U)))
      ∂fiberHaar r.geometry.n
  vacuum (r : FixedRegulator) (m : ℝ) :
    total (imageVacuum r m) = denominator (n:=r.geometry.n*3) r.beta m
  positive (r : FixedRegulator) (m : ℝ) (hm : 0 ≤ m) :
    0 < (total (imageVacuum r m)).re ∧ (total (imageVacuum r m)).im = 0
  sources (r : FixedRegulator) (m : ℝ) (P : SourcePolynomial (fineRegulator r)) {μ : ℝ}
    (h : finiteTest (fineRegulator r) μ P) {S : Set (fineRegulator r).gaugeConfig}
    (hs : MeasurableSet S) :
    total (block (n:=r.geometry.n) (restrict (microscopic (fineRegulator r) m P h) hs)) /
      total (imageVacuum r m) = testIntegral (fineRegulator r) m P S
  measuredWord (r : FixedRegulator) (m : ℝ) (Q : ActualU1FiniteSourceRequest (fineRegulator r))
    (c : (fineRegulator r).gaugeConfig → ℂ) {μ : ℝ}
    (h : finiteTest (fineRegulator r) μ (insertion (fineRegulator r) c Q.rows))
    {S : Set (fineRegulator r).gaugeConfig} (hs : MeasurableSet S) :
    total (block (n:=r.geometry.n) (restrict (microscopic (fineRegulator r) m
      (insertion (fineRegulator r) c Q.rows) h) hs)) / total (imageVacuum r m) =
        measured (fineRegulator r) m Q c S
  saturated (r : FixedRegulator) (U : (fineRegulator r).gaugeConfig)
    (ha : gaugeDensity (fineRegulator r).beta U ≠ 0) :
    ∃ f : Fin (modeCount (fineRegulator r) U) → (fineRegulator r).slots → ℂ,
      seesModes (fineRegulator r) U f ∧
      coefficient (fineRegulator r) masslessTuning
        ⟨modeCount (fineRegulator r) U,fun _ => f⟩ U ≠ 0 ∧
      ∃ (c : (fineRegulator r).gaugeConfig → ℂ)
        (h : finiteTest (fineRegulator r) 1 (insertion (fineRegulator r) c (fun _ => f))),
        Continuous c ∧
        0 < (total (imageDensity r masslessTuning _ h) /
          total (imageVacuum r masslessTuning)).re

end XuGap.Su2Construction.Block
end
