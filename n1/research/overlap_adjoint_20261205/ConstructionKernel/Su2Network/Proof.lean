import Su2Network.Statement

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted XuGap.Su2Construction.Scalar
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01

theorem proveRealChartLaw : RealChartLaw where
  skew := generator_skew
  span := span_skew
  bound := generator_norm
  reverse := move_reverse
  determinant := det_exp_two
  commutator := basis_bracket
  conjugate := conjugation
  adjoint := chart_adjoint
  physical := real_chart
  center := startSU2

theorem proveSeriesLaw : SeriesLaw where
  minimum := extent_realized
  radius := room
  operator := relative_rows
  trace := logarithm_local
  analytic := power_series
  orders := vertex_permutations
  series := homogeneous_sum

theorem proveRootedLaw : RootedLaw where
  constant := log_zero
  tail := rooted_tail
  first := first_four
  norm := uniform_vertices
  value := physical_power

end XuGap.Su2Construction.Network
end
