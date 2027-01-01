import Su2Construction.ProbeStatement

/-! Statements on the physical vacuum and the simultaneous transformation.
The nonzero classes are not premises of this proposition. -/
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

structure PhysicalAxialLaw (r : FixedRegulator) : Prop where
  physical_four (U : r.gaugeConfig) (ha : U ∈ closure {V | gaugeDensity r.beta V ≠ 0}) :
    (4:ℤ) ∣ indexValue r U ∧ (4:ℕ) ∣ modeCount r U ∧
      ((rotation U (Complex.I * ((Real.pi / 2:ℝ):ℂ))).det)⁻¹ = 1
  physical_even_partition (m : ℝ) :
    denominator (n := r.geometry.n) r.beta (-m) =
      denominator (n := r.geometry.n) r.beta m
  all_real_partition (m : ℝ) :
    (denominator (n := r.geometry.n) r.beta m).im = 0 ∧
      0 < (denominator (n := r.geometry.n) r.beta m).re
  physical_quarter (q : ActualU1FiniteSourceRequest r)
    (c : r.gaugeConfig → ℂ) (S : Set r.gaugeConfig) :
    measured r masslessTuning (rotateSource r q (Complex.I * ((Real.pi / 2:ℝ):ℂ))) c S =
    measured r masslessTuning q c S
  universal_quarter :
    ∃ T : r.gaugeConfig → Op r.geometry.n,
      (∀ U, T U ^ 4 = 1) ∧
      (∀ (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2) (U : r.gaugeConfig),
        U ∈ closure {V | backgroundWeight r.beta B V ≠ 0} →
        (T U).det = Complex.I ^ modeCount r U ∧
        (∀ m : ℝ, (T U)ᵀ * majoranaMatrix U m * T U = majoranaMatrix U (-m)) ∧
        (∀ (m : ℝ) (k : ℕ) (f : Fin k → r.slots → ℂ),
          fieldWord U (-m) k (fun j => f j ᵥ* T U) =
          fieldWord U m k f * Complex.I ^ modeCount r U)) ∧
      (∀ (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2)
        (m : ℝ) (k : ℕ) (f : r.gaugeConfig → Fin k → r.slots → ℂ) (c : r.gaugeConfig → ℂ),
        backgroundSource r.beta (-m) B (fun U j => f U j ᵥ* T U) c =
          backgroundSource r.beta m B f (fun U => c U * Complex.I ^ modeCount r U) ∧
        (Continuous f → Continuous c →
          Continuous (fun U => c U * ((backgroundWeight r.beta B U : ℂ) *
            fieldWord U (-m) k (fun j => f U j ᵥ* T U))))) ∧
      (∀ (m : ℝ) (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)
        (S : Set r.gaugeConfig),
        measured r (-m) ⟨q.degree,fun U j => q.rows U j ᵥ* T U⟩ c S = measured r m q c S)
  reduce_flux :
    (∀ B, closedBackground B → ∀ U : r.gaugeConfig,
      U ∈ closure {V | backgroundWeight r.beta B V ≠ 0} →
      Complex.I ^ modeCount r U = (-1:ℂ) ^ (fluxParity B 0).val) ↔
    (∀ p : Plane → ZMod 2, p ≠ 0 → ∀ U : r.gaugeConfig,
      U ∈ closure {V | backgroundWeight r.beta (sheet r.geometry.n (alternatingPeriods p)) V ≠ 0} →
      Complex.I ^ modeCount r U =
        (-1:ℂ) ^ (fluxParity (sheet r.geometry.n (alternatingPeriods p)) 0).val)

def AxialConstruction : Prop :=
  MicroscopicConstruction ∧
  (∀ r, PhysicalAxialLaw r ∧
    ∀ B, CenterLaw r B ∧ ∀ U, U ∈ closure {V | backgroundWeight r.beta B V ≠ 0} →
      AxialLaw r B U) ∧
  (∀ s : ActualU1ResidualStage, FiniteStage s.reference s.mass ∧
    HaarLaw s.reference s.mass ∧ LocalityLaw s.reference s.mass ∧ PhysicalAxialLaw s.reference ∧
    (∀ q, measured s.reference s.mass q (fun _ => 1) Set.univ = s.read q.degree q.rows) ∧
    ∀ B, CenterLaw s.reference B ∧
      ∀ U, U ∈ closure {V | backgroundWeight s.reference.beta B V ≠ 0} →
        AxialLaw s.reference B U)

end XuGap.Su2Construction
end
