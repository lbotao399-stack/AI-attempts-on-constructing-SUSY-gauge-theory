import Su2Scalar.Statement

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01

theorem provePositiveLaw : PositiveLaw where
  precision := lifted_fixed
  segmentSkew := segment_skew
  path := segment_unit
  real := segment_real
  strict := segment_positive
  original := positive
  norm := lift_size
  logs := log_bounds

theorem proveFlatLaw : FlatLaw where
  flat := flat_subtracted
  density := density_bound
  recover := reassemble
  allWeights := normalized_factor
  gaussian := normalize_noise

theorem proveExpansionLaw : ExpansionLaw where
  jacobi := det_jacobi
  derivative := series_deriv
  exponential := det_series
  ratio := relative_bound
  ratioDet := det_ratio
  reality := relative_real
  physical := physical_series

end XuGap.Su2Construction.Scalar
end
