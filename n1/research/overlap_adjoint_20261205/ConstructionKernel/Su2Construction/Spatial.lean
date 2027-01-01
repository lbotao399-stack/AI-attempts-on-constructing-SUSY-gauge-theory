import Su2Construction.SpatialStatement
import Su2Construction.Temporal
import Su2Construction.DressUniform

/-! The same gauge, mass and slots carry the common embedding and the
uniform approximation. The boxes are the original equal-sided ones. -/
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

theorem spatial_construction : SpatialConstruction := by
  refine ⟨temporal_construction,proveBoxLaw,proveRadiusLaw,proveDressLaw,?_⟩
  intro s
  obtain ⟨hf,_,hl,_,ht,hh,hc,hs,hq,_⟩ := temporal_construction.2.2 s
  refine ⟨hf,hl,ht,hh,hc,hs,proveDressLaw _,?_,?_⟩
  · intro q
    have eq := hq q
    rw [chart_insert] at eq
    exact eq
  · intro hm d p P h hd S
    have he := dress_difference h hd p
    exact (integral_difference hm s.mass_le_one le_rfl S
      (dress_contraction h).1 he.1).trans he.2.1

#print axioms spatial_construction

end XuGap.Su2Construction
end
