import Su2Construction.LocalStatement
import Su2Construction.CenterData

/-! Joint statement for the center and axial calculations. The physical
law is still the unmodified law. Every external integral is undivided.
For a nonzero six-period assignment the topological sign identification
is explicitly reduced, not assumed. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1GaugeAdmissionU01 ActualU1WilsonFrameU01 ActualU2APShiftPower

open SeaRoots

structure CenterLaw (r : FixedRegulator) (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2) :
    Prop where
  periods (hb : closedBackground B) (x : Site r.geometry.n) (μ ν : Fin 4) :
    period B x μ ν = period B 0 μ ν
  classify (C : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2) (hb : closedBackground B)
      (hc : closedBackground C) :
    sixPeriods B = sixPeriods C ↔ ∃ η, B + coboundary η = C
  representative (hb : closedBackground B) :
    ∃ η, B + coboundary η = sheet r.geometry.n (alternatingPeriods (sixPeriods B))
  all_classes (p : Plane → ZMod 2) :
    closedBackground (sheet r.geometry.n (alternatingPeriods p)) ∧
      sixPeriods (sheet r.geometry.n (alternatingPeriods p)) = p
  count : Fintype.card (Plane → ZMod 2) = 64
  closed_shift (η : Link r.geometry.n → ZMod 2) (hb : closedBackground B) :
    closedBackground (B + coboundary η)
  parity_shift (η : Link r.geometry.n → ZMod 2) (x : Site r.geometry.n) :
    fluxParity (B + coboundary η) x = fluxParity B x
  corrected_face (η : Link r.geometry.n → ZMod 2) (U : r.gaugeConfig)
      (x : Site r.geometry.n) (μ ν : Fin 4) :
    corrected (B + coboundary η) (centerLift η * U) x μ ν = corrected B U x μ ν
  lift (η : Link r.geometry.n → ZMod 2) (U : r.gaugeConfig) (m : ℝ) :
    backgroundWeight r.beta (B + coboundary η) (centerLift η * U) = backgroundWeight r.beta B U ∧
    wilsonH (centerLift η * U) = wilsonH U ∧
    majoranaMatrix (centerLift η * U) m = majoranaMatrix U m ∧
    indexValue r (centerLift η * U) = indexValue r U ∧ modeCount r (centerLift η * U) = modeCount r U
  site (η : Link r.geometry.n → ZMod 2) (g : Frames r.geometry.n) (U : r.gaugeConfig) :
    SeaRoots.gauge g (centerLift η * U) = centerLift η * SeaRoots.gauge g U ∧
    backgroundWeight r.beta B (SeaRoots.gauge g U) = backgroundWeight r.beta B U
  center_integral (η : Link r.geometry.n → ZMod 2) (m : ℝ) {k : ℕ}
      (f : r.gaugeConfig → Fin k → r.slots → ℂ) (c : r.gaugeConfig → ℂ) :
    backgroundSource r.beta m (B + coboundary η) (fun V => f (centerLift η * V))
      (fun V => c (centerLift η * V)) = backgroundSource r.beta m B f c
  site_integral (m : ℝ) (g : Frames r.geometry.n) {k : ℕ}
      (f F : r.gaugeConfig → Fin k → r.slots → ℂ) (c C : r.gaugeConfig → ℂ)
      (hf : ∀ U, backgroundWeight r.beta B U ≠ 0 →
        F (SeaRoots.gauge g U) = fun j => f U j ᵥ* star (frame g))
      (hc : ∀ U, backgroundWeight r.beta B U ≠ 0 → C (SeaRoots.gauge g U) = c U) :
    backgroundSource r.beta m B F C = backgroundSource r.beta m B f c
  integrable (m : ℝ) {k : ℕ} (f : r.gaugeConfig → Fin k → r.slots → ℂ)
      (c : r.gaugeConfig → ℂ) (hf : Continuous f) (hc : Continuous c) :
    Integrable (fun U => c U * ((backgroundWeight r.beta B U : ℂ) * fieldWord U m k (f U)))
      (linkMeasure r.geometry.n)
  original (m : ℝ) (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ) :
    backgroundSource r.beta m 0 q.rows c / denominator (n := r.geometry.n) r.beta m =
      measured r m q c Set.univ
  test (U : r.gaugeConfig) (h : backgroundWeight r.beta B U ≠ 0) :
    ∃ f : Fin (modeCount r U) → r.slots → ℂ, seesModes r U f ∧
      fieldWord U masslessTuning (modeCount r U) f ≠ 0 ∧
      ∃ c : r.gaugeConfig → ℂ, Continuous c ∧
        0 < (backgroundSource r.beta masslessTuning B (fun _ => f) c).re
  rotate (z : ℂ) {k : ℕ} (f : r.gaugeConfig → Fin k → r.slots → ℂ) (c : r.gaugeConfig → ℂ) :
    backgroundSource r.beta masslessTuning B (fun V j => f V j ᵥ* rotation V z) c =
      backgroundSource r.beta masslessTuning B f
        (fun V => c V * Complex.exp (z * (indexValue r V:ℂ)))

structure AxialLaw (r : FixedRegulator) (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2)
    (U : r.gaugeConfig) : Prop where
  faces (x : Site r.geometry.n) (μ ν : Fin 4) (h : μ < ν) :
    ‖(1:Mat2) - corrected B U x μ ν‖ ≤ (1/120:ℝ)
  spectral (i : r.slots) : (1/4:ℝ) ≤ ((actual_wilson_hermitian U).eigenvalues i)^2
  orientation (m : ℝ) : Skew (orderedMatrix (majoranaMatrix U m)) ∧
    conj (vacuum U m) = vacuum U m ∧ (0 < m → 0 < (vacuum U m).re) ∧
    (0 ≤ m → 0 ≤ (vacuum U m).re) ∧
    vacuum U (-m) = vacuum U m * Complex.I ^ modeCount r U
  modes : Module.finrank ℂ (plusModes r U) + Module.finrank ℂ (minusModes r U) = modeCount r U ∧
    Even (Module.finrank ℂ (plusModes r U)) ∧ Even (Module.finrank ℂ (minusModes r U)) ∧
    Even (indexValue r U) ∧ |indexValue r U| ≤ (modeCount r U:ℤ)
  necessary {k : ℕ} (f : Fin k → r.slots → ℂ) (h : fieldWord U masslessTuning k f ≠ 0) :
    modeCount r U ≤ k ∧ seesModes r U f
  saturation (f : Fin (modeCount r U) → r.slots → ℂ) :
    fieldWord U masslessTuning (modeCount r U) f ≠ 0 ↔ seesModes r U f
  exists_word : ∃ f : Fin (modeCount r U) → r.slots → ℂ,
      fieldWord U masslessTuning (modeCount r U) f ≠ 0
  trace : (axialQ U).trace = (indexValue r U : ℂ)
  locally_constant :
    ∀ᶠ V in 𝓝[closure {W | backgroundWeight r.beta B W ≠ 0}] U, indexValue r V = indexValue r U
  invariance (z : ℂ) : (rotation U z)ᵀ * majoranaMatrix U masslessTuning * rotation U z =
    majoranaMatrix U masslessTuning
  jacobian (α : ℝ) : ((rotation U (Complex.I * α)).det)⁻¹ =
    Complex.exp (-Complex.I * α * (indexValue r U:ℂ))
  left_source (z : ℂ) {k : ℕ} (f : Fin k → r.slots → ℂ) :
    leftSourceCoefficient U masslessTuning k (fun j => f j ᵥ* rotation U z) =
      leftSourceCoefficient U masslessTuning k f * Complex.exp (z * (indexValue r U:ℂ))
  infinitesimal (m : ℝ) :
    (axialQ U)ᵀ * majoranaMatrix U m + majoranaMatrix U m * axialQ U =
      (2 * (m:ℂ)) • (charge * (1 - overlap U) * chir * (1 - overlap U))
  ward (m : ℝ) {k : ℕ} (f : Fin k → r.slots → ℂ) :
    wordHit (orderedMatrix (majoranaMatrix U m))
      (orderedMatrix ((2 * (m:ℂ)) • (charge * (1 - overlap U) * chir * (1 - overlap U))))
      (orderRows f) (orderRows (fun j => f j ᵥ* axialQ U)) =
      fieldWord U m k f * (indexValue r U:ℂ)
  quarter : (rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det = Complex.I ^ modeCount r U ∧
    (((4:ℤ) ∣ indexValue r U ∧ Complex.I ^ modeCount r U = 1) ∨
      (¬ (4:ℤ) ∣ indexValue r U ∧ Complex.I ^ modeCount r U = -1))
  zero_flux (hb : closedBackground B) (hz : sixPeriods B = 0) :
    (4:ℤ) ∣ indexValue r U ∧ (4:ℕ) ∣ modeCount r U ∧
    ((rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det)⁻¹ = 1 ∧
    Complex.I ^ modeCount r U = (-1:ℂ) ^ (fluxParity B 0).val

end XuGap.Su2Construction
end
