import Su2Joint.Statement

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Block CliffordAlgebra

theorem proveExteriorLaw : ExteriorLaw where
  finite := decomposable
  nonneg := nonnegative
  unit := exterior_one
  letter := exterior_gen
  separation := exterior_separates
  add := exterior_add
  product := exterior_mul
  homogeneous := exterior_scale
  dual := supporting
  gaugeBound := uniform_finite
  gaugeNonneg := uniform_nonneg
  gaugeSeparation := uniform_separates
  gaugeAdd := uniform_add
  gaugeProduct := uniform_mul
  gaugeScalar := uniform_scale
  gaugeAverage := uniform_haar
  tags := tag_embedding

theorem proveGaussianLaw : GaussianLaw where
  gram := center_word
  moments := center_cost
  complete := gaussian_contraction
  normalization := reference_ordered
  scalar := reference_unit
  pair := reference_pair
  idempotent := projection_square
  symmetric := projection_real
  noise := spread_square
  energy := spread_energy
  conditionalMatrix := reverse_matrix
  radius := strict_radius
  rowBound := radius_two
  stationaryLaw := stationary
  bilinear := transfer
  contraction := conditional_bound
  sourceContraction := tagged_bound

theorem proveDensityLaw : DensityLaw where
  physical := push_physical
  conditionalCost := push_cost
  allTags := tagged_cost
  arbitraryDepth := tower_cost
  sameAction := tower_physical
  volume := extensive
  matrixNorm := difference_norm
  smallMatrix := difference_small
  bump := bump_bound
  collarCost := collar_bound
  gaugeWeight := gauge_bound
  exponential := weight_cost
  allPolynomials := original
  originalReading := exact_read
  originalMeasure := actual_physical
  spectator := multiply_physical
  insertionNorm := multiply_cost
  generalPrice := all_mass
  unitRange := sharp_cost
  towerBound := tower_actual_cost

theorem proveSourceLaw : SourceLaw where
  extraction := tagged_coefficient
  retained := recorded_extract
  retainedPhysical := recorded_physical
  sourceSign := supplied_order
  ordered := loaded_physical
  price := complete_cost
  finalPrice := complete_tower
  allFibers := complete_fiber

theorem proveRescalingLaw : RescalingLaw where
  interchange := back_transfer
  norm := back_bound
  arbitraryDegree := back_chart
  mean := back_row
  covariance := pair_matrix
  meanRow := row_loss
  meanProduct := degree_loss
  physical := physical_length

end XuGap.Su2Construction.Joint
end
