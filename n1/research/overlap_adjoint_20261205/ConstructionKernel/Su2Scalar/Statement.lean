import Su2Scalar.Ratio

/-! The oriented scalar on every component, its complete finite subtraction and the convergent trace series at the physical center. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01

structure PositiveLaw : Prop where
  precision {n : ℕ} [NeZero n] {β : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) :
    (slotSwap (n*3)).fixed (charge * lifted U m)
  segmentSkew {n : ℕ} [NeZero n] {β : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m s : ℝ) :
    (charge * segment (lifted U m) s)ᵀ = -(charge * segment (lifted U m) s)
  path {n : ℕ} [NeZero n] {β : ℝ} {U : Config (n*3)} {m : ℝ} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (hm : 0 ≤ m)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : IsUnit (segment (lifted U m) s)
  real {n : ℕ} [NeZero n]
      {β : ℝ}
      {U : Config (n*3)}
      (e : Even n)
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (m s : ℝ) :
    conj (pf (segment (lifted U m) s)) = pf (segment (lifted U m) s)
  strict {n : ℕ} [NeZero n] {β : ℝ} {U : Config (n*3)} {m : ℝ} (e : Even n) (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (hm : 0 ≤ m) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    0 < (pf (segment (lifted U m) s)).re
  original {n : ℕ} [NeZero n]
      {β : ℝ}
      {U : Config (n*3)}
      {m : ℝ}
      (e : Even n)
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m) :
    0 < (pf (lifted U m)).re ∧ ((pf (lifted U m)).re:ℂ) = pf (lifted U m) ∧
    pf (lifted U m)^2 = (lifted U m).det
  norm {n : ℕ} [NeZero n]
      {β : ℝ}
      {U : Config (n*3)}
      {m : ℝ}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m) :
    ‖lifted U m‖ ≤ max 1 m + 1
  logs {n : ℕ} [NeZero n]
      {β : ℝ}
      {U : Config (n*3)}
      {m : ℝ}
      (e : Even n)
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m) :
    -(6*((n*3:ℕ):ℝ)^4) * Real.log 10000 ≤ Real.log (pf (lifted U m)).re ∧
    Real.log (pf (lifted U m)).re ≤ 6*((n*3:ℕ):ℝ)^4 * Real.log (max 1 m + 1)

structure FlatLaw : Prop where
  flat (n : ℕ) [NeZero n] (m : ℝ) :
    vacuumLog (1:Config (n*3)) m = 0
  density {n : ℕ} [NeZero n]
      {β : ℝ}
      {U : Config (n*3)}
      {m : ℝ}
      (e : Even n)
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m) :
    |vacuumLog U m| ≤ 6*((n*3:ℕ):ℝ)^4 * (Real.log 10000 + Real.log (max 1 m + 1))
  recover {n : ℕ} [NeZero n]
      {β : ℝ}
      {U : Config (n*3)}
      {m : ℝ}
      (e : Even n)
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m) :
    pf (lifted (1:Config (n*3)) m) * (Real.exp (vacuumLog U m) : ℂ) = pf (lifted U m)
  allWeights {n : ℕ} [NeZero n] {m : ℝ} (e : Even n) (hm : 0 ≤ m) (U : Config (n*3)) (β : ℝ) (w : ℂ) :
    (gaugeDensity β U:ℂ) * (3:ℂ)⁻¹^(6*n^4) *
      (pf (lifted (1:Config (n*3)) m) * (Real.exp (vacuumLog U m):ℂ)) * w =
    (gaugeDensity β U:ℂ) * pf (lifted U m) * w / gaussian n 3 1
  gaussian {n : ℕ} [NeZero n] (e : Even n) (p : Bra (Slot n)) :
    (3:ℂ)⁻¹^(6*n^4) * gaussian n 3 p = empty n (wick n (-(1/3:ℂ)) p)

structure ExpansionLaw : Prop where
  jacobi {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (z : ℂ) (h : IsUnit (1 - z • A)) :
    HasDerivAt (fun w : ℂ => (1 - w • A).det)
      (-(1 - z • A).det * ((1 - z • A)⁻¹ * A).trace) z
  derivative {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : Matrix I I ℂ) {R : ℝ} (hR : 0 < R)
    (h : R * ‖A‖ < 1) {z : ℂ} (hz : ‖z‖ < R) :
    HasDerivAt (series A) (((1-z • A)⁻¹ * A).trace) z
  exponential {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (A : Matrix I I ℂ) (h : ‖A‖ < 1) :
    Complex.exp (-series A 1) = (1-A).det
  ratio {n : ℕ} [NeZero n]
      {β : ℝ}
      {U : Config (n*3)}
      {m M : ℝ}
      {Z : Links (n*3)}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
      (hM : m ≤ M)
    (hz : ‖Z-actual U‖ ≤ width M) : ‖relative U m Z‖ ≤ 1/2
  ratioDet {n : ℕ} [NeZero n]
      {β : ℝ}
      {U : Config (n*3)}
      {m M : ℝ}
      {Z : Links (n*3)}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      (hm : 0 ≤ m)
      (hM : m ≤ M)
    (hz : ‖Z-actual U‖ ≤ width M) :
    (lifted U m).det * Complex.exp (-series (relative U m Z) 1) = (full m Z).det
  reality {n : ℕ} [NeZero n] {β : ℝ} {U V : Config (n*3)} {m : ℝ} (h : U ∈ closure {W | gaugeDensity β W ≠ 0})
    (hv : V ∈ closure {W | gaugeDensity β W ≠ 0}) (hm : 0 ≤ m) :
    (slotSwap _).fixed (relative U m (actual V))
  physical {n : ℕ} [NeZero n]
      {β : ℝ}
      {U V : Config (n*3)}
      {m M : ℝ}
      (e : Even n)
      (h : U ∈ closure {W | gaugeDensity β W ≠ 0})
    (hv : V ∈ closure {W | gaugeDensity β W ≠ 0}) (hm : 0 ≤ m) (hM : m ≤ M)
    (hz : ‖actual V-actual U‖ ≤ width M) :
    ((vacuumLog V m - vacuumLog U m : ℝ) : ℂ) =
      -(1/2:ℂ) * series (relative U m (actual V)) 1

end XuGap.Su2Construction.Scalar
end
