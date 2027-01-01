import Su2Mass.Statement
import Su2Mass.Array
import Su2Mass.Saturated

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

open ActualD01SpectralProjection

theorem proveMassEndpoint : MassEndpoint where
  squared := vacuum_squared
  product := vacuum_product
  spectrum := energy_interval
  monotone := partition_increasing
  partition := partition_difference
  localBound := test_mass
  normalized := normalized_difference
  variationBound := variation
  comparison := event_variation
  trajectory := temporary_bounds
  stage := temporary_stage
  massLimit := stage_limit
  array := coefficient_array
  arrayLimit := array_limit
  event := mass_endpoint
  rate := polynomial_rate
  rows := list_price
  polynomial := polynomial_endpoint
  spectator := source_endpoint
  residual := residual_endpoint
  singular := saturated_endpoint

end XuGap.Su2Construction
end
