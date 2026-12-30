import Regularity.NoBlind
import Regularity.RadialRegion

/-!
# A fixed covering ball and the center-independent cell estimate
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


def box : Set Vec := Set.Icc 0 1

def coverBall : Set Vec := Metric.closedBall 0 7

def disk (a : Vec) (z : ℝ) : Set Vec := {x | radSq a x ≤ 2*z}

theorem disk_measurable (a : Vec) (z : ℝ) : MeasurableSet (disk a z) :=
  (isClosed_le (radial_smooth a).continuous continuous_const).measurableSet

theorem box_bound {a : Vec} (b : a ∈ box) : ‖a‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (b.1 i)]
  exact b.2 i

theorem cell_rad {a x : Vec} (b : a ∈ box) (h : x ∈ unitCell) : radSq a x ≤ 4 := by
  have l := in_box h
  calc
    radSq a x ≤ ∑ _ : Fin 4, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      have t : (0:ℝ) ≤ x i := l.1 i
      have u : x i ≤ 1 := l.2 i
      have r : (0:ℝ) ≤ a i := b.1 i
      have s : a i ≤ 1 := b.2 i
      unfold coordFn
      nlinarith [mul_nonneg (show 0 ≤ 1-(x i-a i) by linarith)
        (show 0 ≤ 1+(x i-a i) by linarith)]
    _ = 4 := by simp

theorem in_region {a x : Vec} (h : radSq a x ≤ 32) : x ∈ region a 6 := by
  show radSq a x < 6^2
  linarith

theorem in_cover {a x : Vec} (b : a ∈ box) (h : radSq a x ≤ 32) : x ∈ coverBall := by
  rw [coverBall,Metric.mem_closedBall]
  have t := region_ball (by norm_num : (0:ℝ)<6) (in_region h)
  have u := dist_triangle x a 0
  rw [dist_zero_right a] at u
  linarith [box_bound b]

theorem disk_subset {a : Vec} {z : ℝ} (b : a ∈ box) (m : z ≤ 1) : disk a z ⊆ coverBall :=
  fun _ h => in_cover b ((show _ ≤ 2*z from h).trans (by linarith))

#print axioms XuGap.MagneticGrid.Regularity.box
#print axioms XuGap.MagneticGrid.Regularity.coverBall
#print axioms XuGap.MagneticGrid.Regularity.disk
#print axioms XuGap.MagneticGrid.Regularity.disk_measurable
#print axioms XuGap.MagneticGrid.Regularity.box_bound
#print axioms XuGap.MagneticGrid.Regularity.cell_rad
#print axioms XuGap.MagneticGrid.Regularity.in_region
#print axioms XuGap.MagneticGrid.Regularity.in_cover
#print axioms XuGap.MagneticGrid.Regularity.disk_subset

end XuGap.MagneticGrid.Regularity
