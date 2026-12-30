import RegularTilePair
import RegularPeriod

/-!
# The exact sum of translated integrals on the unit cell
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)
local instance : IsProbabilityMeasure unitMeasure := unitMeasure_probability
open Metric
variable {k l : Shift} {K L : Set Vec}

theorem average_period (X : CellSpace) (a : ContDiff ℝ ∞ f) (b : HasCompactSupport f) :
    (∫ x, ⟪X x,periodTest f x⟫_ℂ ∂unitMeasure) =
      ∑' k, ∫ x, ⟪X x,colorPull k f x⟫_ℂ ∂unitMeasure := by
  obtain ⟨s,t⟩ := finite_pulls (isCompact_Icc (a:=(0:Vec)) (b:=1)) b
  have e : ∀ᵐ x ∂unitMeasure, x ∈ unitCell :=
    ae_restrict_mem (MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico))
  have z (k : Shift) (m : k ∉ s) : (∫ x, ⟪X x,colorPull k f x⟫_ℂ ∂unitMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [e] with x h
    rw [t x (in_cube h) k m,inner_zero_right]
    rfl
  rw [tsum_eq_sum z,←integral_finset_sum s (fun k _ =>
    compact_pair X (regular_pull k a).continuous)]
  apply integral_congr_ae
  filter_upwards [e] with x h
  rw [periodTest,tsum_eq_sum (t x (in_cube h)),inner_sum]

theorem sum_tiles {h : Vec → ℂ} (a : Integrable h) :
    (∫ x, h x) = ∑' k, ∫ x in coverTile k, h x := by
  have m : IntegrableOn h (⋃ k, coverTile k) := a.integrableOn
  have c := integral_iUnion tile_measurable tile_disjoint m
  rwa [tiles_all,Measure.restrict_univ] at c

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.average_period
#print axioms XuGap.MagneticGrid.sum_tiles
