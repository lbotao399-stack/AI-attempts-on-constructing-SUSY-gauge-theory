import Su2Fine.Pointwise

/-! The physical first lift on the whole admitted support, including the unshifted kernel and every spin cut. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01 SeaRoots
open ActualU1WilsonGapAlgebraU01 (Switch)

structure WilsonLaw : Prop where
  chord (u : SU2) :
    ‖adMatrix u - 1‖ ≤ 2 * ‖(1:Mat2) - fundamental u‖
  face {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (x : Site n) (μ ν : Fin 4) (hμν : μ < ν) :
    ‖adMatrix (plaquetteGroup U x μ ν)-1‖ ≤ (1/60:ℝ)
  closedSwitch {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (μ ν : Fin 4) (hμν : μ < ν) : Switch (shift U μ) (shift U ν) (1/60)
  slack {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    ‖slack (wilsonH U)‖ ≤ 511/512
  spectrum {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (i : Slot n) :
    707/1000 ≤ |(actual_wilson_hermitian U).eigenvalues i| ∧
      |(actual_wilson_hermitian U).eigenvalues i| ≤ 7293/1000
  shifted {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    ‖(actualWilsonFrame U).H0 + (4:ℂ) • (1:Op n) - (8:ℂ) • overlap U‖ ≤ 3293/1000
  gradientIdentity {n : ℕ} [NeZero n] (U : Config n) (v : Test (Slot n)) :
    2 * form ((actualWilsonFrame U).H0) v =
      gradient U v - 2 * len v^2
  gradientBound {n : ℕ} [NeZero n] {β : ℝ} {U : Config n} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (v : Test (Slot n)) :
    gradient U v ≤ 293/500 * len v^2 + 16 * len v * len (overlap U *ᵥ v)

structure CellLaw : Prop where
  lineIdentity (z : Fin 3 → ℂ) :
    ‖∑ i, z i‖^2 + 3 * line z =
      3 * ∑ i, ‖z i‖^2 + ‖z 0 - 2*z 1 + z 2‖^2
  wholeCube (f : Site 3 → ℂ) :
    (∑ u, ‖f u‖^2) ≤ ‖(1/9:ℂ) * ∑ u, f u‖^2 + ∑ μ, ∑ u, edge f μ u
  allSpins {n : ℕ} (f : Test (Slot (n*3))) :
    len f^2 ≤ len (collapse n *ᵥ f)^2 + ∑ μ, internal f μ
  internalSigns {n : ℕ} [NeZero n] (x : Site n) (u : Site 3) (μ : Fin 4) (hu : coord u μ ≠ 2) :
    advance (cells n (x,u)) μ = cells n (x,advance u μ) ∧
      spinSeam (cells n (x,u)) μ = 1
  paths {n : ℕ} [NeZero n] {β : ℝ} {U : Config (n*3)}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (x : Site n)
    (μ : Fin 4) (u : Site 3) (hu : coord u μ ≠ 2) :
    defect U x μ u (tree U x u) (tree U x (advance u μ)) ≤ error μ
  sum : ∑ μ, error μ ^ 2 ≤ (1/64:ℝ)
  transport {n : ℕ} [NeZero n] (U : Config (n*3)) (μ : Fin 4) {β : ℝ} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    ‖frame (transport U) * shift U μ - compareShift U μ‖ ≤ error μ
  polynomial {n : ℕ} [NeZero n] {β : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (v : Test (Slot (n*3))) :
    len v^2 ≤ len (average U *ᵥ v)^2 + 6/5 * gradient U v + 3/32 * len v^2

structure LiftLaw : Prop where
  rank {n : ℕ} (U : Config (n*3)) :
    Function.Surjective (average U).mulVec ∧
    Fintype.card (Slot n) = 12 * n^4 ∧
    Fintype.card (Slot (n*3)) = 81 * Fintype.card (Slot n)
  translation {n l : ℕ} (T : Test (Slot n) →ₗ[ℂ] Test (Slot l)) (p : Combined n l) :
    ExteriorAlgebra.map (translate (-T)) (ExteriorAlgebra.map (translate T) p) = p
  tests {n l : ℕ} (T : Test (Slot n) →ₗ[ℂ] Test (Slot l))
    (p : Bra (Slot n)) (q : Bra (Slot l)) :
    ExteriorAlgebra.map (translate T)
      (ExteriorAlgebra.map (jointRow (0 : Test (Slot n) →ₗ[ℂ] Test (Slot l))) p *
       ExteriorAlgebra.map (includeFine n l) q) =
    ExteriorAlgebra.map (jointRow T) p * ExteriorAlgebra.map (includeFine n l) q
  quadraticCoefficient {n : ℕ} [NeZero n] (U : Config (n*3)) (m : ℝ) :
    ExteriorAlgebra.map (LinearMap.snd ℂ _ _) (action U m) =
      (1/2:ℂ) • quadratic (charge * lifted U m)
  noise {n : ℕ} [NeZero n] (U : Config (n*3)) (m : ℝ) :
    ExteriorAlgebra.map (translate (mean U).vecMulLinear) (action U m) =
      (1/2:ℂ) • (ExteriorAlgebra.map (includeFine n (n*3)) (quadratic (majoranaMatrix U m)) +
        (3:ℂ) • ExteriorAlgebra.map (jointRow 0) (quadratic charge))
  originalIntegral {n : ℕ} (U : Config (n*3)) (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    integrateNoise n (n*3) (1/3) (ExteriorAlgebra.map (translate (mean U).vecMulLinear)
      (ExteriorAlgebra.map (jointRow (0 : Test (Slot n) →ₗ[ℂ] Test (Slot (n*3)))) p *
        ExteriorAlgebra.map (includeFine n (n*3)) q)) = pull (mean U) (1/3) p * q
  precision {n : ℕ} [NeZero n] (U : Config (n*3)) (m : ℝ) :
    charge * lifted U m = majoranaMatrix U m +
      (3:ℂ) • ((mean U)ᵀ * charge * mean U)
  skew {n : ℕ} [NeZero n] {β : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) :
    (charge * lifted U m)ᵀ = -(charge * lifted U m)
  realPart {n : ℕ} [NeZero n] {β : ℝ} {U : Config (n*3)}
    (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) (m : ℝ) (v : Test (Slot (n*3))) :
    form (lifted U m) v = len (overlap U *ᵥ v)^2 + m * len ((1-overlap U) *ᵥ v)^2 +
      len (average U *ᵥ v)^2

structure FineInverseLaw : Prop where
  bound {n : ℕ} [NeZero n] {β : ℝ} {U : Config (n*3)} (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) {m : ℝ} (hm : 0 ≤ m)
    (v : Test (Slot (n*3))) : len v^2 / 10000 ≤ form (lifted U m) v
  inverse {n : ℕ} [NeZero n]
      {β : ℝ}
      {U : Config (n*3)}
      (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
      {m : ℝ}
      (hm : 0 ≤ m) :
    ∀ A ∈ ({lifted U m, charge * lifted U m} : Set (Op (n*3))),
      IsUnit A ∧ IsUnit (star A) ∧ ‖A⁻¹‖ ≤ 10000 ∧ ‖(star A)⁻¹‖ ≤ 10000
  allOutcomes (r : FixedRegulator) {m : ℝ} (hm : 0 ≤ m)
    (V : r.gaugeConfig) (w : Block.Fiber r.geometry.n) :
    let X := rebuild V w
    path X = V ∧
    ((gaugeDensity r.beta X = 0 ∧ Joint.initial (fineRegulator r) m X = 0 ∧
        ∀ p, (Joint.actual (fineRegulator r) m).physical.read X p = 0) ∨
     (gaugeDensity r.beta X ≠ 0 ∧ (charge * lifted X m)ᵀ = -(charge * lifted X m) ∧
      ∀ A ∈ ({lifted X m, charge * lifted X m} : Set (Op (r.geometry.n*3))),
       IsUnit A ∧ IsUnit (star A) ∧ ‖A⁻¹‖ ≤ 10000 ∧ ‖(star A)⁻¹‖ ≤ 10000))

end XuGap.Su2Construction.Fine
end
