import Su2Construction.TemporalStatement
import Su2Construction.Axial
import Su2Construction.SmearRead
import Su2Construction.TestUnits

/-! The temporal algebra evaluates the very same Berezin coefficients
at every stage of the positive residual trajectory. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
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

theorem temporal_construction : TemporalConstruction := by
  refine ⟨axial_construction,fun r => ⟨proveTestLaw r,proveTimeLaw r,proveChartLaw r,
    proveSmearLaw r⟩,?_⟩
  intro s
  obtain ⟨hf,hh,hl,ha,hq,_⟩ := axial_construction.2.2 s
  refine ⟨hf,hh,hl,ha,proveTestLaw _,proveTimeLaw _,proveChartLaw _,proveSmearLaw _,?_,?_⟩
  · intro q
    rw [chart_insert,test_on_word s.mass q,hq q]
  · exact fun h _ _ => pairing_bound h s.mass_le_one le_rfl

#print axioms temporal_construction

end XuGap.Su2Construction
end
