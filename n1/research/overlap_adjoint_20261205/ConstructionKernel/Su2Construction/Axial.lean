import Su2Construction.AxialStatement
import Su2Construction.Microscopic
import Su2Construction.CenterGauge
import Su2Construction.CenterModes
import Su2Construction.CenterPositive
import Su2Construction.FluxReduction
import Su2Construction.MassQuarter

/-! Joint finite theorem on the physical data and all external probes. -/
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

variable (r : FixedRegulator) (B : Site r.geometry.n → Fin 4 → Fin 4 → ZMod 2)

theorem proveCenterLaw : CenterLaw r B where
  periods := period_origin B
  classify := six_iff B
  representative := normalized_sheet B
  all_classes := fun p => ⟨sheet_closed p,sheet_realizes p⟩
  count := plane_count
  closed_shift := shift_closed B
  parity_shift := shift_parity B
  corrected_face := lift_corrected B
  lift := fun η U m => ⟨lift_weight B η U r.beta,lift_wilson η U,lift_kernel η U m,lift_index r η U⟩
  site := fun η g U => ⟨center_site η g U,background_gauge B r.beta g U⟩
  center_integral := fun η m => lift_source B η r.beta m
  site_integral := fun m g => bg_gauge_source r m g
  integrable := fun m => background_integrable B r.beta m
  original := zero_source r
  test := bg_detect r
  rotate := fun z _ f c => bg_axial_source r z f c B

theorem proveAxialLaw (U : r.gaugeConfig)
    (ha : U ∈ closure {V | backgroundWeight r.beta B V ≠ 0}) : AxialLaw r B U where
  faces := closed_chord B r.beta U ha
  spectral := background_gap B r.beta U ha
  orientation := fun m => ⟨bg_skew_majorana r.beta U m ha,bg_vacuum_real r.beta U m r.geometry.even ha,
    bg_vacuum_positive r.beta U r.geometry.even ha m,
    bg_vacuum_nonnegative r.beta U r.geometry.even ha m,bg_mass_change_vacuum r U ha m⟩
  modes := ⟨bg_count_chiral r U ha,bg_plus_even r U ha,bg_minus_even r U ha,
    bg_index_even r U ha,bg_index_bound r U ha⟩
  necessary := bg_necessary_modes r U ha
  saturation := fun f => bg_exact_saturation r U ha f rfl
  exists_word := bg_first_physical_source r U ha
  trace := bg_axial_index r U ha
  locally_constant := local_index_constant r U ha
  invariance := bg_rotation_invariance U r.beta ha
  jacobian := bg_inverse_jacobian r U ha
  left_source := bg_rotated_coefficient r U ha
  infinitesimal := axial_mass_hit U r.beta ha
  ward := bg_axial_ward r U ha
  quarter := ⟨bg_quarter_det r U ha,bg_quarter_dichotomy r U ha⟩
  zero_flux := fun hb hz => trivial_flux r B hb hz U ha

theorem provePhysicalAxialLaw : PhysicalAxialLaw r where
  physical_four := physical_four r
  physical_even_partition := physical_even_partition r
  all_real_partition := all_real_partition r
  physical_quarter := physical_quarter r
  universal_quarter := universal_quarter r
  reduce_flux := reduce_flux r

theorem axial_construction : AxialConstruction := by
  refine ⟨microscopic_construction,fun r => ⟨provePhysicalAxialLaw r,
    fun B => ⟨proveCenterLaw r B,proveAxialLaw r B⟩⟩,?_⟩
  intro s
  obtain ⟨f,h,l,q⟩ := microscopic_construction.2.2.2 s
  exact ⟨f,h,l,provePhysicalAxialLaw s.reference,q,
    fun B => ⟨proveCenterLaw s.reference B,proveAxialLaw s.reference B⟩⟩

#print axioms axial_construction

end XuGap.Su2Construction
end
