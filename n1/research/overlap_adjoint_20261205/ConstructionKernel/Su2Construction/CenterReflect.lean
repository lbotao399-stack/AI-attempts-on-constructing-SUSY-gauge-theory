import Su2Construction.CenterPhase

/-! AllMassSign with the corrected support. A single fourth root of
the identity works at every mass and insertion degree for each U. -/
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
open ActualU1AdjointAlgebraU01 ActualU1BlockShiftU01 ActualU1AdjointChordU01
open ActualU1WilsonGapAlgebraU01 ActualU1MatrixSpectralU01 ActualU1PolarityConvergenceU01
open ActualU1PolaritySpectralU01

attribute [local instance] slot_nonzero
variable (r : FixedRegulator) {B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2}
  (U : r.gaugeConfig) (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0})
include ha

theorem bg_mass_change : ∃ T : Op r.geometry.n, T^4 = 1 ∧
    T.det = Complex.I ^ modeCount r U ∧
    ∀ m : ℝ, Tᵀ * majoranaMatrix U m * T = majoranaMatrix U (-m) := by
  obtain ⟨S,P,o⟩ := odd_plane (bg_actual_axial U r.beta ha) _ (bg_herm_pair U r.beta ha)
  refine ⟨completedSign S P Complex.I,o.four,?_,bg_reverse_mass o r.beta ha⟩
  have h : P.trace = (modeCount r U:ℂ) := by rw [o.kernel.trace,count_herm r U]
  rw [← o.mul_phase,Matrix.det_mul,bg_orientation o r.beta ha r.geometry.even,one_mul]
  exact o.kernel.determinant (bg_actual_axial U r.beta ha).herm h _ Complex.I_ne_zero

theorem bg_mass_change_source : ∃ T : Op r.geometry.n, T^4 = 1 ∧
    ∀ (m : ℝ) (k : ℕ) (f : Fin k → r.slots → ℂ),
      fieldWord U (-m) k (fun j => f j ᵥ* T) =
        fieldWord U m k f * Complex.I ^ modeCount r U := by
  obtain ⟨T,h,d,e⟩ := bg_mass_change r U ha
  refine ⟨T,h,fun m k f => ?_⟩
  have t := source_congruence _ T (bg_skew_majorana r.beta U m ha) f
  rw [e,d] at t
  exact t

theorem bg_mass_change_vacuum (m : ℝ) :
    vacuum U (-m) = vacuum U m * Complex.I ^ modeCount r U := by
  obtain ⟨T,_,d,e⟩ := bg_mass_change r U ha
  have t := vacuum_congruence _ T (bg_skew_majorana r.beta U m ha)
  rw [e,d] at t
  exact t

end XuGap.Su2Construction
end
