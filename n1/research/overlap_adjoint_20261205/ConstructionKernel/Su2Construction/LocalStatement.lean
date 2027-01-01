import Su2Construction.HaarStatement
import Su2Construction.Range

/-! B01 on the same finite stage and mass. L counts the terms kept in
the binomial series. Admission, spin ordering, saturation, and source
normalization are those of the joint regulator theorem. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01

open scoped ComplexOrder
open ActualU1WilsonGapAlgebraU01 ActualU1WilsonFrameU01

structure LocalityLaw (r : FixedRegulator) (m : ℝ) : Prop where
  plaquette_local (U V : r.gaugeConfig) (x : Site r.geometry.n) (μ ν : Fin 4)
      (h : agreeAt 1 x U V) :
    plaquette U x μ ν = plaquette V x μ ν ∧
    plaquetteWeight r.beta (plaquette U x μ ν) = plaquetteWeight r.beta (plaquette V x μ ν)
  wilson_rows : LocalRows 1 (wilsonH (n := r.geometry.n))
  polynomial_rows (L : ℕ) : LocalRows (1+2*L) (partialOverlap (n := r.geometry.n) L)
  kernel_rows (L : ℕ) :
    LocalRows (1+2*L) (fun U : r.gaugeConfig => partialKernel L U m)
  overlap_tail (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0) (L : ℕ) :
    ‖overlap U - partialOverlap L U‖ ≤ 256 * (1023/1024:ℝ)^L
  kernel_tail (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0) (L : ℕ) :
    ‖majoranaMatrix U m - partialKernel L U m‖ ≤ |1-m| * (256 * (1023/1024:ℝ)^L)
  off_diagonal (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0) (L : ℕ) (i j : r.slots)
      (ha : ¬ reachable (1+2*L) i.1 j.1) :
    ‖overlap U i j‖ ≤ 256 * (1023/1024:ℝ)^L ∧
    ‖majoranaMatrix U m i j‖ ≤ |1-m| * (256 * (1023/1024:ℝ)^L)
  local_dependence (U V : r.gaugeConfig) (hu : gaugeDensity r.beta U ≠ 0)
      (hv : gaugeDensity r.beta V ≠ 0) (L : ℕ) (i j : r.slots) (ha : agreeAt (1+2*L) i.1 U V) :
    ‖overlap U i j - overlap V i j‖ ≤ 512 * (1023/1024:ℝ)^L ∧
    ‖majoranaMatrix U m i j - majoranaMatrix V m i j‖ ≤
      |1-m| * (512 * (1023/1024:ℝ)^L)
  no_extra_soft_modes :
    ((28:ℂ) • (star (overlap 1) * overlap (1:r.gaugeConfig)) -
      ∑ μ : Fin 4, star (1 - shift (1:r.gaugeConfig) μ) * (1 - shift 1 μ)).PosSemidef
  free_energy (v : r.slots → ℂ) :
    (∑ μ : Fin 4, ∑ i, ‖v i - (shift 1 μ *ᵥ v) i‖^2) ≤
      28 * ∑ i, ‖(overlap 1 *ᵥ v) i‖^2
  full_source (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0) :
    let k := Module.finrank ℂ (LinearMap.ker (massive U m).mulVecLin)
    ∃ f : Fin k → r.slots → ℂ, fieldWord U m k f ≠ 0

def MicroscopicConstruction : Prop :=
  RegulatedConstruction ∧
  (∀ r m, 0 ≤ m → FiniteStage r m ∧ HaarLaw r m ∧ LocalityLaw r m) ∧
  (∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (r : FixedRegulator) (U : r.gaugeConfig),
    gaugeDensity r.beta U ≠ 0 →
    ‖overlap U - partialOverlap L U‖ < ε ∧
    ∀ m ∈ Set.Icc (0:ℝ) 1, ‖majoranaMatrix U m - partialKernel L U m‖ < ε) ∧
  (∀ s : ActualU1ResidualStage,
    FiniteStage s.reference s.mass ∧ HaarLaw s.reference s.mass ∧ LocalityLaw s.reference s.mass ∧
    ∀ q, measured s.reference s.mass q (fun _ => 1) Set.univ = s.read q.degree q.rows)

end XuGap.Su2Construction
end
