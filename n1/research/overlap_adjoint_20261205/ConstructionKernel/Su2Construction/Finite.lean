import Su2Construction.Statement
import Su2Construction.Mesh
import Su2Construction.Domain
import Su2Construction.Rows
import Su2Construction.Saturation
import Su2Construction.Removal

/-! One construction at every prescribed finite regulator. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open ActualU1WilsonFrameU01 ActualU2APShiftPower ActualU2GaugeMass

open SeaRoots ActualU1AdjointAlgebraU01 Equiv

theorem provePrescription : Prescription where
  spin_boundary := spin_boundary
  nonempty_mesh := nonempty_mesh
  fixed_side := fixed_side
  iterated_sides := iterated_sides
  stage_at_side := stage_at_side
  mass_range := mass_range
  residual_bound := residual_bound
  measured_residual := measured_residual

theorem proveCompactGauge (r : FixedRegulator) (m : ℝ) : CompactGauge r m where
  compact := inferInstance
  probability := links_probability _
  full := links_full _
  positive_link := identity_gauge_positive _
  product := product_law
  orientation := ordered_orientation r.geometry
  orthogonal := fun g => ⟨frame_transpose g,cancel_left g⟩
  action := fun g U => ⟨invariant_density _ g U, turn_majorana g U m,
    invariant_vacuum r.geometry g U m⟩
  collar_domain := collar_domain r
  closed_slack := closed_slack r
  gauge_covered := gauge_covered r
  gauge_word := gauge_word r m
  gauge_density := gauge_density r m
  gauge_expectation := gauge_expectation r m
  gauge_tested := gauge_tested r m
  gauge_measured := fun g => gauge_measured r g m
  gauge_field := gauge_field r
  gauge_equation := gauge_equation r m
  path_transport := fun g U => path_transport g U
  clover_transport := fun g U => clover_transport g U
  curvature_transport := fun g U => curvature_transport g U
  current_row := fun g U => current_row g U
  trace_row := fun g U => trace_row g U
  row_algebra := fun g U => row_algebra g U

theorem proveOrientation (r : FixedRegulator) (m : ℝ) : Orientation r m where
  oriented := oriented r m
  mass_continuity := fun {_} {_} => mass_continuity r
  positive_to_zero := fun {_} {_} => positive_to_zero r

theorem proveOrderedSources (r : FixedRegulator) (m : ℝ) (hm : 0 ≤ m) : OrderedSources r m where
  physical := (finite_laws r).physical
  saturation_all_masses := saturation_all_masses r m hm
  survives_in_the_integral := survives_in_the_integral r
  detect_weighted := detect_weighted r m
  measured_original := measured_original r m
  measured_integrable := measured_integrable r m
  left_sign := left_sign r m
  measured_permutation := measured_permutation r m
  measured_repeat := measured_repeat r m
  measured_degree := measured_degree r m
  withEquation_domain := withEquation_domain r m
  measured_equation := measured_equation r m
  measured_slot := measured_slot r m
  separated_slot := separated_slot r m
  physical_pair := physical_pair r m hm

theorem proveFullWeight (r : FixedRegulator) (m : ℝ) : FullWeight r m where
  slots := slotCount_eq _
  finite_coefficient := finite_coefficient r m
  spectral_kernel := spectral_kernel r m

theorem proveAuxiliaryRemoval (r : FixedRegulator) (m : ℝ) (hm : 0 ≤ m) : AuxiliaryRemoval r m where
  remove_polynomial := fun {_} {_} => remove_polynomial r m
  remove_before_division := fun {_} {_} => remove_before_division r m hm

theorem proveNormalization (r : FixedRegulator) (m : ℝ) (hm : 0 ≤ m) : Normalization r m where
  partition_law := partition_law r m hm
  coefficient_normalized := coefficient_normalized r m hm
  compact_floor := compact_floor r

theorem finite_stage (r : FixedRegulator) (m : ℝ) (hm : 0 ≤ m) : FiniteStage r m where
  spin := provePrescription.spin_boundary r.geometry
  gauge := proveCompactGauge r m
  skew := proveOrientation r m
  sources := proveOrderedSources r m hm
  weight := proveFullWeight r m
  cutoff := proveAuxiliaryRemoval r m hm
  vacuum := proveNormalization r m hm

theorem finite_construction : FiniteConstruction :=
  ⟨provePrescription,finite_stage,fun r => ⟨finite_laws r,finite_stage r masslessTuning le_rfl⟩,
    fun s => ⟨finite_stage s.reference s.mass (residual_mass_nonneg s),measured_residual s⟩⟩

#print axioms finite_construction

end XuGap.Su2Construction
end
