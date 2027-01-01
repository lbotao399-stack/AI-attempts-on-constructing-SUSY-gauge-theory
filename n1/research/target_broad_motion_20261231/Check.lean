import TargetBroadMotion.ActualSlabDyadicNorm432
import TargetBroadMotion.ActualPrePointHeat432
import TargetBroadMotion.ActualHalfDisjoinedSmallWordContinuity432
import TargetBroadMotion.ActualHalfDisjoinedContinuity432
import TargetBroadMotion.ActualHalfDisjoinedSpatial432
import TargetBroadMotion.ActualPrePointCompleteMotion432
import TargetBroadMotion.ActualHalfDisjoinedCoreMotion432
import TargetBroadMotion.ActualHalfDisjoinedCompletedMotion432
import TargetBroadMotion.ActualPrePointCompactIntegrand432
import TargetBroadMotion.ActualPrePointKernelPatch432
import TargetBroadMotion.ActualPrePointOverlap432
import TargetBroadMotion.ActualPrePointTensorBump432
import TargetBroadMotion.ActualHalfDisjoinedRayScalars432
import TargetBroadMotion.ActualHalfDisjoinedFinitePartition432
import TargetBroadMotion.ActualHalfDisjoinedArbitraryWordContinuity432
import TargetBroadMotion.ActualHalfDisjoinedWordMotionContinuity432
import TargetBroadMotion.ActualHalfDisjoinedCompletedMotionFromPeriods432
import TargetBroadMotion.ActualPrePointGlobalChartRead432

/-! Verification client for the 18-module `TargetBroadMotion` cluster
(Packet 223 Broad Motion + Packet 230 Global Chart + all upstream/sibling modules).
Checks 11 exact headline theorem signatures (no weakening);
`verify.py` dynamically appends axiom queries for every declaration in `declarations.tsv`. -/

section HeadlineSignatures

open Paper Complex MeasureTheory Filter Metric
open TargetReconstruction TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain
open TargetReconstruction.Periodic.Chain.Broad TargetReconstruction.Words
open TargetReconstruction.Reconstruction.ActualSelected
open TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open scoped Topology ContDiff SchwartzMap ComplexConjugate InnerProductSpace BigOperators NNReal

-- Target 1: ActualHalfDisjoinedFinitePartition432
example {I : Type} [DecidableEq I] (A : Finset I)
    (y : I → Space) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ T : Test →ₗ[ℂ] Test,
      (∀ f, tsupport (T f) ⊆ ⋃ j ∈ A, closedBall (y j) ρ) ∧
      ∀ f : Test, tsupport f ⊆ ⋃ j ∈ A, closedBall (y j) (ρ / 2) → T f = f :=
  finiteBallCutoff A y hρ

example {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ} {k : ℕ}
    (law : SmearedLaws W) (v : Fin k → V)
    (K : Fin k → Set Space) (hc : ∀ i, IsCompact (K i))
    (hsep : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (T : Fin k → Test →ₗ[ℂ] Test) (hT : ∀ j f, tsupport (T j f) ⊆ K j) :
    ∃ L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ,
      ∀ g, L g = W (word v fun j => T j (g j)) :=
  multilinear_sets law v K hc hsep T hT

-- Target 2: ActualHalfDisjoinedArbitraryWordContinuity432
example {V α : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
    {k : ℕ} {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ)
    (law : SmearedLaws W) (C : Constants V)
    (bound : ∀ κ c w, InCells ℓ κ c w → ‖W w‖ ≤ C.factors κ c w)
    (v : Fin k → V) (f : Fin k → Test)
    (hc : ∀ i, HasCompactSupport (f i))
    (sep : ∀ i j, i ≠ j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), δ ≤ dist x y)
    (a : α → Fin k → Space) (l : Filter α)
    (ha : ∀ i, Tendsto (fun t => a t i) l (𝓝 0)) :
    Tendsto (fun t => W (word v (fun i => shift (a t i) (f i)))) l (𝓝 (W (word v f))) :=
  arbitraryWordShiftTendsto hℓ hδ law C bound v f hc sep a l ha

-- Target 3: ActualHalfDisjoinedWordMotionContinuity432
example {V α : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w)))
    (w : Word V) (hw : HalfDisjoined w)
    (a : α → Space) (l : Filter α) (ha : Tendsto a l (𝓝 0)) :
    Tendsto (fun t => W (actualHalfReflect o (Point.move (a t) w) ++ Point.move (a t) w))
      l (𝓝 (W (actualHalfReflect o w ++ w))) ∧
    Tendsto (fun t => W (actualHalfReflect o (Point.move (a t) w) ++ w))
      l (𝓝 (W (actualHalfReflect o w ++ w))) :=
  actualHalfCompactMotionTendsto o d S W p lim w hw a l ha

-- Target 4: ActualHalfDisjoinedCompletedMotionFromPeriods432
example {V H : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (o : Ops V) (d : ℕ → ℝ) (S : ℕ → Word V → ℂ) (W : Word V → ℂ)
    (p : PeriodicLaws o d S)
    (lim : ∀ w, Disjoined w → Tendsto (fun i => S i w) atTop (𝓝 (W w)))
    (read : (HalfDisjoinedWord (V := V) →₀ ℂ) →ₗ[ℂ] H)
    (dense : DenseRange read)
    (gram : ∀ u v : HalfDisjoinedWord (V := V),
      ⟪read (.single u 1), read (.single v 1)⟫_ℂ =
        W (actualHalfReflect o u.val ++ v.val)) :
    ∃ (T : ℝ≥0 → H →L[ℂ] H) (U : actualSpatialSub → H →L[ℂ] H),
      (∀ (t : ℝ≥0) (w : HalfDisjoinedWord (V := V)),
        T t (read (.single w 1)) =
          read (.single ⟨Point.move (actualEarlierVector t) w.val,
            actualHalfMove _ (actualEarlierVectorHalf t) w.2⟩ 1)) ∧
      (∀ (a : actualSpatialSub) (w : HalfDisjoinedWord (V := V)),
        U a (read (.single w 1)) =
          read (.single ⟨Point.move a.val w.val, actualHalfMove _ (le_of_eq a.2) w.2⟩ 1)) ∧
      T 0 = 1 ∧ (∀ s t, T (s + t) = T s * T t) ∧
      (∀ t ψ, ‖T t ψ‖ ≤ ‖ψ‖) ∧
      (∀ t x y, ⟪T t x, y⟫_ℂ = ⟪x, T t y⟫_ℂ) ∧
      (∀ t ψ, 0 ≤ (⟪ψ, T t ψ⟫_ℂ).re) ∧
      U 0 = 1 ∧ (∀ a b, U (a + b) = U a * U b) ∧
      (∀ a ψ, ‖U a ψ‖ = ‖ψ‖) ∧
      (∀ t a, T t * U a = U a * T t) ∧
      (∀ ψ, Tendsto (fun t => T t ψ) (𝓝 0) (𝓝 ψ)) ∧
      (∀ ψ, Tendsto (fun a => U a ψ) (𝓝 0) (𝓝 ψ)) :=
  actualHalfCompletedMotionsFromPeriods o d S W p lim read dense gram

-- Target 5: ActualPrePointGlobalChartRead432
example {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (K : Points V) (W : Word V → ℂ) (law : SmearedLaws W)
    (overlap : ∀ k (x : Fin k → Space) (n m : UnitDirection),
      strictTime (directionChart n x) → strictTime (directionChart m x) →
      actualLocalKernel o K n x = actualLocalKernel o K m x)
    (smooth : ∀ k v, ContDiffOn ℝ ∞
      (fun x => actualPatchedKernel o K k x v) {x | Function.Injective x})
    (localRead : ∀ k (n : UnitDirection) (v : Fin k → V) (g : Fin k → Test),
      Disjoined (word v g) →
      (∀ x : Fin k → Space, (∀ i, x i ∈ tsupport (g i)) →
        strictTime (directionChart n x)) →
      W (word v g) = ∫ x : Fin k → Space, (∏ i, g i (x i)) * actualLocalKernel o K n x v) :
    ∀ w, Disjoined w → W w = value (actualPatchedKernel o K) w :=
  actualGlobalChartRead o K W law overlap smooth localRead

example {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (K : Points V) (W : Word V → ℂ)
    (strict : ∀ k v, ContDiffOn ℝ ∞ (fun x => K k x v) {x | strictTime x})
    (localRead : ∀ k (n : UnitDirection) (v : Fin k → V) (g : Fin k → Test),
      Disjoined (word v g) →
      (∀ x : Fin k → Space, (∀ i, x i ∈ tsupport (g i)) →
        strictTime (directionChart n x)) →
      W (word v g) = ∫ x : Fin k → Space, (∏ i, g i (x i)) * actualLocalKernel o K n x v) :
    ∀ k (x : Fin k → Space) (n m : UnitDirection),
      strictTime (directionChart n x) → strictTime (directionChart m x) →
      actualLocalKernel o K n x = actualLocalKernel o K m x :=
  actualOverlapFromFullLocalReads o K W strict localRead

-- Sibling: ActualHalfDisjoinedRayScalars432
example (a b c d : ℂ) (ha : a.im = 0) (hd : d.im = 0)
    (h1 : (a + b + c + d).im = 0) (hI : (a + I * b - I * c + d).im = 0) :
    conj c = b :=
  actualHalfRayHermitianScalar a b c d ha hd h1 hI

-- Upstream: ActualPrePointCompactIntegrand432, ActualPrePointKernelPatch432, ActualPrePointTensorBump432
example {V : Type} [AddCommGroup V] [Module ℂ V]
    (W : Word V → ℂ) (G : Points V)
    (read : ∀ w, Disjoined w → W w = value G w)
    (smooth : ∀ k v, ContDiffOn ℝ ∞ (fun x => G k x v) {x | Function.Injective x})
    {k : ℕ} (x : Fin k → Space) (hx : Function.Injective x) (v : Fin k → V) :
    IsPointValue W x v (G k x v) :=
  actualPointValueFromSelectedIntegral W G read smooth x hx v

example {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (K : Points V)
    (strict : ∀ k v, ContDiffOn ℝ ∞ (fun x => K k x v) {x | strictTime x})
    (overlap : ∀ k (x : Fin k → Space) (n m : UnitDirection),
      strictTime (directionChart n x) → strictTime (directionChart m x) →
      actualLocalKernel o K n x = actualLocalKernel o K m x) :
    ∀ k v, ContDiffOn ℝ ∞ (fun x => actualPatchedKernel o K k x v)
      {x | Function.Injective x} :=
  actualPatchedKernelSmooth o K strict overlap

example {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (K : Points V) (W : Word V → ℂ)
    (strict : ∀ k v, ContDiffOn ℝ ∞ (fun x => K k x v) {x | strictTime x})
    (read : ∀ k (n : UnitDirection) (v : Fin k → V)
      (g : Fin k → Test) (ρ : (Fin k → Space) → ℝ),
      (∀ i, HasCompactSupport (g i)) →
      (∀ y, (∏ i, g i (y i)) = (ρ y : ℂ)) →
      tsupport ρ ⊆ {y | strictTime (directionChart n y)} →
      Integrable (fun y => ρ y • actualLocalKernel o K n y v) ∧
      (∫ y, ρ y • actualLocalKernel o K n y v) =
        W (List.ofFn fun i => (v i, g i))) :
    ∀ k v, ContDiffOn ℝ ∞ (fun y => actualPatchedKernel o K k y v)
      {y | Function.Injective y} :=
  actualPatchedKernelFromPhysicalReads o K W strict read

end HeadlineSignatures
