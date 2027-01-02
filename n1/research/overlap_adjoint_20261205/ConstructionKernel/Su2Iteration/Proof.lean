import Su2Iteration.Statement

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open SeaRoots CliffordAlgebra

theorem provePathLaw : PathLaw where
  periods := refinement
  length := edges_count
  steps := edges_walk
  link := edges_path
  cuts := edges_sign
  gauge := coarsen_gauge
  cover := all_histories
  unsolved := History.entries
  integral := nested_integral
  everyFiber := inserted_fiber
  partialProduct := split_links

theorem proveDilationLaw : DilationLaw where
  entry := hierarchical_entry
  realMatrix := hierarchical_real
  isometry := hierarchical_orthogonal
  chargeForm := hierarchical_charge
  chiral := hierarchical_chir
  physical := dilation_scale
  contact := dilation_charge
  gauge := dilation_gauge
  split := split_average

theorem proveCompositionLaw : CompositionLaw where
  covarianceStep := covariance_step
  positive := covariance_pos
  compose := compose_pull
  one := chain_normalization
  centered := chain_centered
  translate := chain_translation
  chainAction := chain_pull
  addition := covariance_add
  composeActual := split_kernel
  projection := cross_projection
  scalar := mixed_scalar
  orderedPair := mixed_pair
  reversePair := mixed_reverse

theorem proveRetainedLaw : RetainedLaw where
  associative := split_image
  sameKernel := unmarked_image
  fiber := iterated_fiber
  totalWeight := iterated_total
  physical := iterated_physical
  event := iterated_event
  allMarks := transmit_observable
  pointwise := inserted_nested
  integral := inserted_integral
  physicalMarks := marked_physical

theorem proveTransportLaw : TransportLaw where
  left := left_equation
  trace := trace_identity
  mass := actual_bilinear
  ward := microscopic_ward
  change := microscopic_change
  massless := massless_change
  contact := current_identity
  derivative := chain_variation
  marks := transmitted_variation
  transformedWeight := conditional_change
  component := current_read
  divergenceIdentity := divergence
  allSources := marked_ward
  finiteChange := marked_change
  unitTest := final_unit
  fineIdentity := final_ward

end XuGap.Su2Construction.Block
end
