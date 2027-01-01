import Su2Block.Statement
import Su2Block.Detection

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

open SeaRoots CliffordAlgebra

theorem proveHaarBlock : HaarBlock where
  spacing := scales
  pieces := piece_injective
  inside := internal
  finalPiece := last
  spin := cuts
  freeCount := free_count
  solvedLink := rebuild_solved
  freeLinks := rebuild_free
  inverse := rebuild_path
  surjective := all_fibers
  preserves := coordinates_haar
  rebuilds := rebuild_haar
  continuous := rebuild_continuous
  integral := haar_formula
  fiberBound := Bounded.fiber
  pathGauge := path_gauge

theorem proveAverageLaw : AverageLaw where
  internal := leg_step
  parallel := tree_gauge
  entry := average_cell
  realMatrix := average_transpose
  coisometry := average_orthogonal
  chargeForm := average_charge
  chiral := average_chir
  physical := mean_cell
  transported := mean_gauge
  contact := mean_contact

theorem proveMajoranaBlock : MajoranaBlock where
  precision := pf_precision
  moment := gaussian_read
  normalized := gaussian_unit
  pair := gaussian_pair
  centered := gaussian_wick
  spectators := noise_berezin
  translate := translation
  unit := kernel_identity
  rule := pull_rule
  unique := pull_unique

theorem proveImageLaw : ImageLaw where
  separation := separated
  word := observable_word
  factor := block_density
  unnormalized := block_total
  marked := retained
  event := block_event
  original := image_read
  vacuum := image_partition
  positive := image_positive
  sources := image_sources
  measuredWord := image_measured
  saturated := saturated_image

end XuGap.Su2Construction.Block
end
