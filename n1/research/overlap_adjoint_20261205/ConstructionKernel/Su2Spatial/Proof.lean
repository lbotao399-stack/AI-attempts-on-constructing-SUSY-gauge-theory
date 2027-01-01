import Su2Spatial.Statement
import Su2Spatial.QuasiReading

noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram Torus
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1300000
set_option maxRecDepth 4500

theorem proveSpatialTestLaw : SpatialTestLaw where
  unit := physicalLocal.unit
  add := physicalLocal.add
  smul := physicalLocal.smul
  mul := physicalLocal.mul
  translate := physicalLocal.translate
  reflection := physicalLocal.reflection
  change := physicalLocal.change
  compose := physicalLocal.compose
  times := physicalLocal.times
  gauge := physicalLocal.gauge
  graded := graded_local
  odd := spatial_odd
  polynomial := localTest.polynomial
  degree := localTest.degree

theorem proveCellTestLaw : CellTestLaw where
  unit := physicalCell.unit
  add := physicalCell.add
  smul := physicalCell.smul
  mul := physicalCell.mul
  translate := physicalCell.translate
  reflection := physicalCell.reflection
  change := physicalCell.change
  compose := physicalCell.compose
  times := physicalCell.times
  spatial := physicalCell.spatial
  borel := cellScalar.borel
  locality := cellScalar.locality
  placement := cell_coordinates
  moving := cellTest.moving
  polynomial := cellTest.polynomial
  odd := cold_odd

theorem proveQuasilocalLaw : QuasilocalLaw where
  contains := cellTest.quasi
  add := quasilocal.add
  smul := quasilocal.smul
  mul := quasilocal.mul
  full := quasilocal.dress
  translate := quasilocal.translate
  reflect := quasilocal.reflect
  time := quasilocal.time
  times := quasilocal.times
  smear := quasilocal.smear
  tail := time_tail

theorem proveSpatialLimitLaw {r : ℕ → FixedRegulator} {m : ℝ} (hr : commonWords r m)
    (hm : 0 < m) (hu : m ≤ 1) (ht : ∀ j i, (r j).geometry.n.time = (r i).geometry.n.time)
    (hs : Tendsto (fun j => (r j).geometry.n.space) atTop atTop) : SpatialLimitLaw r m where
  converges := commonWords.converges hr
  normalized := commonWords.normalized hr hm
  linear := commonWords.linear hr
  translated := commonWords.translated hr
  adjoint := commonWords.adjoint hr
  pair := commonWords.pair hr
  hermitian := commonWords.hermitian hr
  defect := commonWords.defect hr
  lower := commonWords.lower hr
  uniform := commonWords.bounds hr hm hu ht hs
  smear := commonWords.smear hr hm hu ht hs

theorem proveThermalLimitLaw {R : ℕ → ℕ → FixedRegulator} {β m : ℝ}
    (hc : commonThermal R m) (hs : spatialFamily R β m) (hm : 0 < m) (hu : m ≤ 1) : ThermalLimitLaw R m where
  converges := commonThermal.converges hc hs
  joint := commonThermal.joint hc hs
  normalized := commonThermal.normalized hc hs hm
  linear := commonThermal.linear hc hs
  translated := commonThermal.translated hc hs
  adjoint := commonThermal.adjoint hc hs
  pair := commonThermal.pair hc hs
  hermitian := commonThermal.hermitian hc hs
  pairLimit := commonThermal.jointPair hc hs
  defect := commonThermal.defect hc hs
  lower := commonThermal.lower hc hs
  uniform := commonThermal.bounds hc hs hm hu
  smear := commonThermal.smear hc hs hm hu
  innerExtended := spatialFamily.extended hs hm hu
  extended := commonThermal.extended hc hs hm hu
  nested := commonThermal.extendedJoint hc hs hm hu
  linearExtended := commonThermal.qlinear hc hs hm hu
  translationExtended := commonThermal.qtranslate hc hs hm hu
  adjointExtended := commonThermal.qadjoint hc hs hm hu
  pairExtended := commonThermal.qpair hc hs hm hu
  defectExtended := commonThermal.qdefect hc hs hm hu

theorem proveMarginalLaw : MarginalLaw where
  floor := partition_floor
  pressure := pressure_bound
  entropy := marginal_cost
  uniform := uniform_borel

end Thermal.Su2Construction
end
