import Su2Weighted.Statement

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01

theorem proveLinkLaw : LinkLaw where
  inverse := true_reverse
  orthogonal := actual_reverse
  hop := hop_actual
  reverse := hop_transpose
  hamiltonian := wilson_actual
  polarity := polarity_change
  length := route_length
  homeCell := route_cell
  transport := word_actual
  physicalAverage := avg_actual
  lift := full_actual

theorem proveConjugationLaw : ConjugationLaw where
  positive := width_pos
  real := simultaneous
  averageSeparation := separated_average
  green := separated_inverse
  chart := chart_inverse
  analytic := analytic_ball
  averages := avg_control

theorem proveMarkLaw : MarkLaw where
  axis := at_field
  price := loss_eq
  path := avg_path
  wilsonLinks := marked_wilson
  diracLinks := marked_dirac
  averageLinks := marked_average
  fineLinks := marked_lift
  charged := marked_majorana
  adjoints := marked_adjoint

theorem proveIdealLaw : IdealLaw where
  supported := trace_wilson
  projection := avg_response
  liftedDifference := full_response
  greenDifference := inverse_response
  averageCut := marked_average_decay
  greenCut := marked_inverse_decay
  products := response_cycle

end XuGap.Su2Construction.Weighted
end
