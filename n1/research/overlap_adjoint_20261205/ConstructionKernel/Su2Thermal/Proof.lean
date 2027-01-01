import Su2Thermal.Statement

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/Temporal.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
open Torus SeaRoots

theorem proveTestLaw (r : FixedRegulator) : TestLaw r where
  word := test_on_word
  raw := density_word
  integrable := test_integrable
  representative := integral_agree
  linear := test_linear
  sum := test_add
  odd := test_odd r
  empty := test_empty r
  cost := presentation_bounds
  unit := test_unit_norm r
  zero := test_zero r
  nonnegative := test_nonneg r
  separates := test_separates
  congruent := test_congr
  add := finiteTest.add
  mul := finiteTest.mul
  smul := finiteTest.smul
  triangle := test_triangle
  product := test_mul
  scalar := test_smul
  density := test_dominate
  variation := test_total
  event := test_event
  two_tests := test_product_bound
  fixed := fixed_word
  cell := physical_cell r
  length := physical_length r
  sites := physical_sites
  smeared := physical_smeared

theorem proveTimeLaw (r : FixedRegulator) : TimeLaw r where
  site := time_site
  sign := time_sgn
  spin := mirror_at
  link := reflected_links_read
  shift_word := source_move_word
  reflect_word := source_reflected_word
  period := time_period r
  translate := time_add r
  identity := time_zero r
  reverse := reflected_mul r
  antilinear := reflected_smul r
  additive := reflected_add r
  involution := reflected_twice r
  intertwine := reflected_time r
  shift_finite := time_preserves
  shift_norm := time_isometry
  reflect_finite := reflected_finite
  reflect_norm := reflected_isometry
  translated := move_integral r
  conjugate := reflection_integral r
  gauge_sum := invariantSource.add
  gauge_product := invariantSource.mul
  gauge_scalar := invariantSource.smul
  gauge_translate := invariantSource.move
  gauge_reflect := invariantSource.reflect
  gauge_density := invariant_density_test
  adjoint := pairing_adjoint r
  real_diagonal := pairing_real r
  pair_scalar := pairing_scalar r
  pair_sum := pairing_sum
  bound := pairing_bound
  defect := pairing_defect

theorem proveChartLaw (r : FixedRegulator) : ChartLaw r where
  form := contact_read
  site := contact_site
  field := contact_field
  length := contact_length
  transport := contact_move
  conjugate := contact_reflected
  gauge := contact_gauge r
  expansion := chart_expansion
  inverse := chart_cancel r
  forward := chart_insert r
  faithful := chart_injective r
  read := product_read r
  insert := product_insert r
  associate := product_associative r
  pair := product_pair r
  move := chart_move
  reflect := chart_reflected
  translate_product := product_move r
  reflect_product := product_reflected r
  invariant_chart := invariantSource.wick
  invariant_product := invariantSource.product
  evaluate := product_evaluation r
  pairing := pairing_evaluation r
  norm := product_bound
  isometry := chart_isometry
  word := word_degree
  four := cost_four
  cost := chart_continuous_degree
  finite := chart_finite
  separates := chart_separation
  closed_product := chart_product_finite
  pair_bound := chart_pair_bound

theorem proveSmearLaw (r : FixedRegulator) : SmearLaw r where
  double_period := time_twice r
  residue := word_residue r
  word := time_word_bound
  adjoint := reflected_word r
  translate := shift_word r
  bound := smear_bound
  difference := smear_difference
  limit := smear_limit
  read := smear_read
  invariant := smear_invariant
  reflection := smear_reflected r
  shift := shift_smear r

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/Spatial.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
open Torus SeaRoots

theorem proveBoxLaw : BoxLaw where
  vector := boxVector.bridge
  exterior := boxTest.bridge
  recover := boxTest.recover
  contact := boxVector.contact
  ordered := boxTest.mul
  translated := boxTest.translate
  time := boxTest.time
  reflection := boxTest.reflection
  words := boxTest.times
  chart_change := boxTest.change
  product := boxTest.compose
  reflected_product := boxTest.reflected_product
  wick_bridge := box_chart_bridge
  pair_bridge := box_pair_bridge
  hopping := boxRange.wilson
  polynomial := boxRange.polynomial
  source := boxTest.polynomial

theorem proveDressLaw (r : FixedRegulator) : DressLaw r where
  word := dressed_word
  ordered := dressed_mul
  gauge := invariantSource.dressed_pair
  degree := degreeAtMost.dress
  telescoping := dress_error
  contractive := dress_contraction
  truncation := dress_difference
  contacts := dress_chart_norm
  integral := integral_difference
  pair := pair_difference
  negative := defect_difference

theorem proveRadiusLaw : RadiusLaw where
  words := dress_uniform
  polynomials := dress_polynomial_uniform

end Thermal.Su2Construction
end
end
