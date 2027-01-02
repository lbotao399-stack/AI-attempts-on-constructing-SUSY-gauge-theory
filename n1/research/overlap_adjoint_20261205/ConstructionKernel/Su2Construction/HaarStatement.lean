import Su2Construction.Statement
import Su2Construction.CollarTerms

/-! The full Haar identity as an extension of the very same finite stage.
It is quantified over every smooth test and every rotation, including all
three generators at any one bond. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured

structure HaarLaw (r : FixedRegulator) (m : ℝ) : Prop where
  generator (l : Link r.geometry.n) (a : Fin 3) :
    (colorRotation l a).generator l ≠ 0 ∧
    ∀ k, HasDerivAt (fun t => fundamental ((colorRotation l a).g t k))
      (if k = l then colorBasis a else 0) 0
  smooth_test (R : LinkRotation r.geometry.n) (U : r.gaugeConfig)
      (F : (Link r.geometry.n → Mat2) → ℂ)
      (h : ContDiffAt ℝ 1 F (fun l => fundamental (U l))) :
    Along R.flow (fun V => F (fun l => fundamental (V l))) U
  uniform_test (R : LinkRotation r.geometry.n) (c : r.gaugeConfig → ℂ)
      (hc : ∀ V, Along R.flow c V) :
    ∃ C : ℝ, ∀ V, ‖c V‖ ≤ C ∧ ‖velocity R.flow c V‖ ≤ C
  smooth_currents (R : LinkRotation r.geometry.n) (U : r.gaugeConfig)
      (x : Site r.geometry.n) (μ α : Fin 4) (i : r.slots) :
    Along R.flow (fun V => supercurrentRow V x μ α i) U ∧
    Along R.flow (fun V => curvatureTraceRow V x α i) U
  smooth_equation (R : LinkRotation r.geometry.n) (U : r.gaugeConfig)
      (g : r.gaugeConfig → r.slots → ℂ) (hg : ∀ i, Along R.flow (fun V => g V i) U)
      (h : U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0}) (i : r.slots) :
    Along R.flow (fun V => smearedGluinoRow r.spacing (g V) i) U ∧
    Along R.flow (fun V => equationRow r.spacing m V (g V) i) U
  hit_bump {A : ℝ → Mat2} {d : ℝ} (h : HasDerivAt (fun t => traceReal (A t)) d 0) :
    HasDerivAt (fun t => cutoffBump (A t)) (bumpHit (A 0) d) 0
  hit_collar (R : LinkRotation r.geometry.n) (u : r.gaugeConfig → Mat2)
      (hu : ∀ V, Along R.flow u V) (U : r.gaugeConfig) :
    HasDerivAt (fun t => collar (u (R.flow.move t U))) (collarHit R u U) 0
  hit_density (R : LinkRotation r.geometry.n) (U : r.gaugeConfig) :
    HasDerivAt (fun t => gaugeDensity r.beta (R.flow.move t U)) (densityHit R r.beta U) 0
  full_gauge_hit (R : LinkRotation r.geometry.n) (U : r.gaugeConfig) :
    velocity R.flow (gaugeFactor r.beta) U = (densityHit R r.beta U : ℂ) ∧
    (gaugeDensity r.beta U = 0 → densityHit R r.beta U = 0)
  mass_hit (R : LinkRotation r.geometry.n) (U : r.gaugeConfig)
      (h : gaugeDensity r.beta U ≠ 0) :
    matrixHit R m U = (charge : Op r.geometry.n) * (((1-m:ℝ):ℂ) •
      Matrix.of (fun i j : r.slots => velocity R.flow (fun V => overlap V i j) U))
  dead_hit (R : LinkRotation r.geometry.n) (q : ActualU1FiniteSourceRequest r)
      (c : r.gaugeConfig → ℂ) (U : r.gaugeConfig) (h : gaugeDensity r.beta U = 0) :
    movingWord r.beta m q.rows c U = 0 ∧ movingHit R r.beta m q.rows c U = 0
  translated_request (R : LinkRotation r.geometry.n) (q : ActualU1FiniteSourceRequest r)
      (c : r.gaugeConfig → ℂ) (t : ℝ) :
    (∫ U, movingWord r.beta m q.rows c (R.g t * U) ∂linkMeasure r.geometry.n) /
      denominator (n := r.geometry.n) r.beta m = measured r m q c Set.univ
  haar_undivided (R : LinkRotation r.geometry.n) (q : ActualU1FiniteSourceRequest r)
      (c : r.gaugeConfig → ℂ)
      (hf : ∀ U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0},
        ∀ i j, Along R.flow (fun V => q.rows V i j) U)
      (hc : ∀ U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0}, Along R.flow c U) :
    Continuous (movingWord r.beta m q.rows c) ∧
    Continuous (movingHit R r.beta m q.rows c) ∧
    Integrable (movingWord r.beta m q.rows c) (linkMeasure r.geometry.n) ∧
    Integrable (movingHit R r.beta m q.rows c) (linkMeasure r.geometry.n) ∧
    (∫ U, movingHit R r.beta m q.rows c U ∂linkMeasure r.geometry.n) = 0
  translated_derivative (R : LinkRotation r.geometry.n) (q : ActualU1FiniteSourceRequest r)
      (c : r.gaugeConfig → ℂ)
      (hf : ∀ U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0},
        ∀ i j, Along R.flow (fun V => q.rows V i j) U)
      (hc : ∀ U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0}, Along R.flow c U)
      (t : ℝ) :
    (∀ U, HasDerivAt (fun s => movingWord r.beta m q.rows c (R.g s * U))
        (movingHit R r.beta m q.rows c (R.g t * U)) t) ∧
    HasDerivAt (fun s => (∫ U, movingWord r.beta m q.rows c (R.g s * U) ∂linkMeasure r.geometry.n))
      (∫ U, movingHit R r.beta m q.rows c (R.g t * U) ∂linkMeasure r.geometry.n) t ∧
    (∫ U, movingHit R r.beta m q.rows c (R.g t * U) ∂linkMeasure r.geometry.n) = 0 ∧
    measured r m q c Set.univ * denominator (n := r.geometry.n) r.beta m =
      ∫ U, movingWord r.beta m q.rows c (R.g t * U) ∂linkMeasure r.geometry.n

def RegulatedConstruction : Prop :=
  FiniteConstruction ∧
  (∀ r m, 0 ≤ m → FiniteStage r m ∧ HaarLaw r m) ∧
  (∀ s : ActualU1ResidualStage, FiniteStage s.reference s.mass ∧ HaarLaw s.reference s.mass ∧
    ∀ q, measured s.reference s.mass q (fun _ => 1) Set.univ = s.read q.degree q.rows)

end XuGap.Su2Construction
end
