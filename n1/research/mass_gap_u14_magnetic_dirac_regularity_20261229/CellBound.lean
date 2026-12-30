import Regularity.BoundaryBound
import Regularity.GainBound

/-!
# Recover cell mass from the inner disk and the weighted complement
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


variable {a x : Vec} {z C L K ε : ℝ} {N : ℕ} {u : Vec → Fiber}

theorem amplitude_one (p : 0 < z) (m : z ≤ 1) (N : ℕ) :
    1 ≤ amplitude z N :=
  one_le_pow₀ ((one_le_div (by positivity : 0 < z^2)).mpr (by nlinarith))

theorem weighted_inside (p : 0 < z) (m : z ≤ 1) (n : 1 ≤ N) (b : a ∈ box)
    (h : Test u) (f : x ∈ unitCell) (e : 2*z < radSq a x) :
    density u x ≤ 4*radSq a x*weightedMass a z N (trimmed a h) x := by
  have w := cell_rad b f
  have d := scale_inside p m (show z ≤ radSq a x by linarith) w n
  rw [weightedMass,cut_eval,maskFn,window_middle p e.le (by linarith),
    one_smul,(trimmed_eq h (show radSq a x ≤ 32 by linarith)).eq_of_nhds,
    real_smul_sq,sampleWeight,density]
  linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg ‖u x‖)]

theorem unweight (p : 0 < z) (m : z ≤ 1) (n : 1 ≤ N) (b : a ∈ box)
    (h : Test u) (x : Vec) :
    portion unitCell u x ≤
      (amplitude z N)^2 * portion (disk a z) u x +
      4*radSq a x*weightedMass a z N (trimmed a h) x := by
  have o := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) (rad_nonneg a x))
    (show 0 ≤ weightedMass a z N (trimmed a h) x from sq_nonneg _)
  have i := mul_nonneg (sq_nonneg (amplitude z N)) (portion_nonneg (disk a z) u x)
  by_cases f : x ∈ unitCell
  · rw [portion,Set.indicator_of_mem f]
    rcases le_or_gt (radSq a x) (2*z) with g | g
    · refine le_add_of_le_of_nonneg ?_ o
      rw [portion,Set.indicator_of_mem (show x ∈ disk a z from g)]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (amplitude_one p m N))
    exact le_add_of_nonneg_of_le i (weighted_inside p m n b h f g)
  rw [portion,Set.indicator_of_not_mem f]
  exact add_nonneg i o

#print axioms XuGap.MagneticGrid.Regularity.amplitude_one
#print axioms XuGap.MagneticGrid.Regularity.weighted_inside
#print axioms XuGap.MagneticGrid.Regularity.unweight

end XuGap.MagneticGrid.Regularity
