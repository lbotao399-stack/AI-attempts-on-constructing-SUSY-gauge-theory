import Su2Quartic.Exterior

/-! The physical coarse ket and exact domain for division by its constant coefficient. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Quartic
open XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open XuGap.Su2Construction.Weighted XuGap.Su2Construction.Fine
open CliffordAlgebra
open XuGap.Su2Construction.Scalar
variable {n l : ℕ}


open ActualU1GaugeContinuityU01 ActualU2GaugeMass
variable [NeZero n] {β m : ℝ} {U : Config (n*3)}

theorem physical_image (r : FixedRegulator) (hm : 0 ≤ m) (V : r.gaugeConfig)
    (p : Bra r.slots) :
    (imageVacuum r m).read V p =
      ordered (0:Op r.geometry.n) (p * polynomial r.geometry.even hm r.beta V) := by
  rw [imageVacuum,fiber_image _ hm]
  let f := (ordered (0:Op r.geometry.n)).comp (LinearMap.mulLeft ℂ p)
  change _ = f (Joint.integrate _ V)
  rw [integrate_apply]
  rfl

def partition (β m : ℝ) : Config n → ℝ := integrateFiber (density β m)

theorem constant_term (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    reading n [] (polynomial e hm β V) = (partition β m V:ℂ) := by
  rw [polynomial_read,partition,integrateFiber,integrateFiber,← integral_complex_ofReal]
  simp only [read_empty,mul_one]

theorem partition_continuous (n : ℕ) [NeZero n] (β m : ℝ) :
    Continuous (partition (n:=n) β m) :=
  fiber_continuous (density_continuous n β m)

theorem partition_nonneg (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    0 ≤ partition β m V := integral_nonneg fun _ => density_nonneg e hm β _

theorem partition_pos (e : Even n) (hm : 0 ≤ m) (β : ℝ) (V : Config n) :
    0 < partition β m V ↔ ∃ w, gaugeDensity β (rebuild V w) ≠ 0 := by
  unfold partition integrateFiber
  constructor
  · intro hp
    by_contra! h
    have he : (fun w => density β m (rebuild V w)) = 0 := by
      funext w
      simp [density,h w]
    rw [he] at hp
    change 0 < (∫ _ : Block.Fiber n, (0:ℝ) ∂fiberHaar n) at hp
    rw [integral_zero] at hp
    exact lt_irrefl _ hp
  rintro ⟨w,hw⟩
  have hc : Continuous fun z => density β m (rebuild V z) :=
    (density_continuous n β m).comp ((rebuild_continuous n).comp
      (continuous_id.prodMk (continuous_const (y:=V))))
  have hn : 0 ≤ fun z => density β m (rebuild V z) := fun _ => density_nonneg e hm _ _
  rw [integral_pos_iff_support_of_nonneg hn (fiber_integrable (density_continuous n β m) V)]
  have hh := (density_pos e hm).mpr hw
  letI := OriginalMeasure.gauge_full
  haveI : (fiberHaar n).IsOpenPosMeasure := by unfold fiberHaar; infer_instance
  refine Measure.measure_pos_of_mem_nhds (fiberHaar n) (x:=w) ?_
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hh)] with z hz
  exact ne_of_gt hz

end XuGap.Su2Construction.Quartic
end
