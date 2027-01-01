import Su2Thermal.Statement

/-! Fixed thermal period and common spatial support, with the original
SU(2) coefficients on the diagonal of the two-parameter family. -/
noncomputable section
open MeasureTheory
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
attribute [local instance] slot_nonzero

def square (r : XuGap.ActualFiniteSU2OverlapU01.FixedRegulator) : FixedRegulator :=
  ⟨⟨⟨r.geometry.n,r.geometry.n,inferInstance,inferInstance⟩,
    r.geometry.lower,r.geometry.even,r.geometry.lower,r.geometry.even⟩,
    r.spacing,r.spacing_pos,r.beta,r.beta_nonneg⟩

structure SquareLaw (r : XuGap.ActualFiniteSU2OverlapU01.FixedRegulator) : Prop where
  haar : linkMeasure (square r).geometry.n = XuGap.ActualFiniteSU2OverlapU01.linkMeasure r.geometry.n
  cutoff (U : r.gaugeConfig) :
    gaugeDensity (n:=(square r).geometry.n) r.beta U =
      XuGap.ActualFiniteSU2OverlapU01.gaugeDensity r.beta U
  hopping (U : r.gaugeConfig) (j : Fin 4) :
    shift (n:=(square r).geometry.n) U j = XuGap.ActualFiniteSU2OverlapU01.shift U j
  kernel (U : r.gaugeConfig) (m : ℝ) :
    majoranaMatrix (n:=(square r).geometry.n) U m =
      XuGap.ActualFiniteSU2OverlapU01.majoranaMatrix U m
  oriented (U : r.gaugeConfig) (m : ℝ) :
    vacuum (n:=(square r).geometry.n) U m = XuGap.ActualFiniteSU2OverlapU01.vacuum U m
  partition (m : ℝ) : denominator (n:=(square r).geometry.n) r.beta m =
    XuGap.ActualFiniteSU2OverlapU01.denominator (n:=r.geometry.n) r.beta m
  integral (m : ℝ) (P : XuGap.Su2Construction.SourcePolynomial r) (S : Set r.gaugeConfig) :
    testIntegral (square r) m P S = XuGap.Su2Construction.testIntegral r m P S

structure ThermalLaw (r : FixedRegulator) : Prop where
  slack_norm (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
    ‖slack (wilsonH U)‖ ≤ 1023/1024
  tail (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) (p : ℕ) :
    ‖overlap U - partialOverlap p U‖ ≤ 256 * (1023/1024:ℝ)^p
  vacuum_sign (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) (m : ℝ) (hm : 0 < m) :
    0 < (vacuum U m).re
  partition (m : ℝ) (hm : 0 < m) : 0 < massZ r m ∧
    (massZ r m : ℂ) = denominator (n:=r.geometry.n) r.beta m
  tests : TestLaw r
  time : TimeLaw r
  chart : ChartLaw r
  smear : SmearLaw r
  dress : DressLaw r

/-- One truncation order works at all positive masses above the floor and
on all boxes. The very same approximant intertwines every time word and
the reflected chart on each fixed thermal circle. -/
def ThermalApproximation : Prop :=
  ∀ (d : ℕ) (C μ : ℝ), 0 < μ → μ ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ (b : ℕ) (P : BoxTest), boxTest b P →
      let Y : BoxTest := fun r => dressSource r (partialOverlap p) (P r)
      let a := b+(1+2*p)
      boxTest a Y ∧
      (∀ (r : FixedRegulator) (m : ℝ), μ ≤ m → finiteTest r μ (P r) →
        degreeAtMost r d (P r) → testNorm r μ (P r) ≤ C →
        let X := dressSource r overlap (P r)
        finiteTest r μ X ∧ finiteTest r μ (Y r) ∧
        testNorm r μ (X-Y r) < ε ∧
        (∀ S : Set r.gaugeConfig, ‖testIntegral r m X S - testIntegral r m (Y r) S‖ < ε) ∧
        (∀ z : ℂ, ‖z‖ = 1 → testNorm r μ (chart r z X - chart r z (Y r)) < ε) ∧
        ‖timePair r m X X - timePair r m (Y r) (Y r)‖ < ε ∧
        |max 0 (-(timePair r m X X).re) - max 0 (-(timePair r m (Y r) (Y r)).re)| < ε) ∧
      (∀ (r s : FixedRegulator), 2*a < r.geometry.n.space → 2*a < s.geometry.n.space →
        ∀ (U : r.gaugeConfig) (V : s.gaugeConfig), agreesIn a U V →
        ∀ (k : ℕ) (t : Fin k → ℤ) (Q : BoxTest), boxTest a Q →
        ExteriorAlgebra.map (bridgeRow a r.geometry.n s.geometry.n)
          (composeChart r (reflected r (timeWord r (fun _ => Y r) t)) (Q r) U) =
            composeChart s (reflected s (timeWord s (fun _ => Y s) t)) (Q s) V)

end Thermal.Su2Construction

namespace XuGap.Su2Construction

def ThermalConstruction : Prop :=
  SpatialConstruction ∧
  Thermal.Su2Construction.BoxLaw ∧ Thermal.Su2Construction.RadiusLaw ∧
  (∀ r, Thermal.Su2Construction.ThermalLaw r) ∧
  Thermal.Su2Construction.ThermalApproximation ∧
  (∀ r, Thermal.Su2Construction.SquareLaw r) ∧
  (∀ s : ActualU1ResidualStage, ∀ q : ActualU1FiniteSourceRequest s.reference,
    Thermal.Su2Construction.testIntegral (Thermal.Su2Construction.square s.reference) s.mass
        (Thermal.Su2Construction.insertion (Thermal.Su2Construction.square s.reference)
          (fun _ => 1) q.rows) Set.univ = s.read q.degree q.rows)

end XuGap.Su2Construction
end
