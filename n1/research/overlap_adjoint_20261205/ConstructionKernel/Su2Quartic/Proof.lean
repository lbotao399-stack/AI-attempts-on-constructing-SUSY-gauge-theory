import Su2Quartic.Statement

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Joint XuGap.Su2Construction.Network XuGap.Su2Construction.Schur
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open ActualU1AdmittedPolarityU01 ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open CliffordAlgebra

theorem proveConditionalLaw : ConditionalLaw where
  identify := density_real
  positive := density_pos
  continuousDensity := density_continuous
  allOrders := polynomial_read
  original := physical_image
  constantTerm := constant_term
  continuousPartition := partition_continuous
  positivePartition := partition_pos
  zero := absent

theorem proveConnectedLaw : ConnectedLaw where
  skew := response_skew
  meanSkew := quadratic_skew
  remove := remove_quadratic
  center := connected_read
  restore := connected_restore
  unitBody := body
  mean := second
  cancel := second_cancel
  originalFourth := unnormalized_four
  normalizedFourth := raw_four
  centeredFourth := centered_four
  covariance := connected_vertex
  pairings := raw_split
  collisions := repeated
  full := reconstruct
  allTests := physical_read

theorem provePhysicalLaw : PhysicalLaw where
  test := field_identity
  unlifted := marginal
  retained := fiber_marginal
  ratio := marginal_ratio
  center := covariance_identity
  replicas := original_replicas

theorem proveRowLaw : RowLaw where
  mean := quadratic_row
  both := covariance_row
  finiteVolume := finite_bound
  fromRows := rooted_of_decay
  fromEntries := rooted_of_point
  fromReplicas := rooted_replica

theorem proveDifferenceLaw : DifferenceLaw where
  sign := mixed_polarity
  mass := change_massive
  twoEnds := entry_difference
  response := response_difference
  solvedLink := solved_color
  separation := piece_separation
  fiber := fiber_response
  extension := any_hybrid

end XuGap.Su2Construction.Quartic
end
