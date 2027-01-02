import Su2Schur.Statement

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Joint XuGap.Su2Construction.Network
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open CliffordAlgebra

theorem proveGrassmannLaw : GrassmannLaw where
  complete := full_source
  pair := source_pair
  physical := fine_integration
  zeroWeight := pointwise_image
  fiber := fiber_image
  word := recover_word

theorem proveModeLaw : ModeLaw where
  forwardMap := forward
  inverseMap := backward
  nullityEq := nullity
  lift := augmented_physical
  responseFormula := response_physical
  quadratic := reduced_physical

theorem proveCoefficientLaw : CoefficientLaw where
  auxiliary := physical_unit
  sourceNorm := response_bound
  coarseNorm := reduced_bound
  orderedWord := word_bound
  tags := left_tags
  allOrders := all_coefficients

theorem proveKernelLaw : KernelLaw where
  minimum := route_realized
  charged := route_lower
  order := Budget.degree
  tail := Budget.tail
  skew := transposed_blocks
  values := physical_blocks
  full := common_radius

theorem proveOutputChartLaw : OutputChartLaw where
  opNorm := chart_bounds
  allOrders := chart_coefficients
  polynomial := image_actual
  original := simultaneous

end XuGap.Su2Construction.Schur
end
