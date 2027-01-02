import Su2Exchange.Statement

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Exchange
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
open XuGap.Su2Construction.Fine XuGap.Su2Construction.Weighted XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Joint XuGap.Su2Construction.Network XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open SeaRoots Finset
open scoped Classical

theorem proveTreeLaw : TreeLaw where
  tree := retainTree_law
  reconstruct := restore_retainTree
  haar := raw_measure
  angular := shell_haar
  inverseChart := chart_inverse
  support := admitted_chart
  supportGuard := physical_box
  choice := interior_radius
  protect := protected_face
  positiveBall := admit_ball
  positive := positive_near

theorem proveGaugeIntegralLaw : GaugeIntegralLaw where
  integral := chart_borel
  normalize := physical_exponent
  allFields := chart_exact
  sources := physical_word_chart
  polynomialSource := retained_chart
  sliceTransfer := slice_law

theorem proveNonlinearLaw : NonlinearLaw where
  coarse := chart_path
  average := exact_mean
  transported := all_mean
  lip := chartLink_lip
  adjoint := ad_chord
  fine := link_error
  face := physical_energy
  cells := weighted_fill
  region := region_fill
  weighted := weighted_lower
  lower := stiffness_lower
  upper := stiffness_upper
  remainder := exact_error
  flat := flat_error

theorem proveReplicaCriterion : ReplicaCriterion where
  compress := peierls
  parameters := shared_parameters
  fullRoot := gauge_criterion

end XuGap.Su2Construction.Exchange
end
