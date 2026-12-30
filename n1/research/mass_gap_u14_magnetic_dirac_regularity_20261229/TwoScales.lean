import Regularity.Resolution

/-!
# Independent polynomial costs for the side length and the inverse patch radius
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
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


variable {δ c D Q W P n m : ℝ} {N : ℕ}

def tolerance (c : ℝ) := min (1/64) (c/2048)

theorem tolerance_pos (p : 0 < c) : 0 < tolerance c :=
  lt_min (by norm_num) (by positivity)

def simultaneousCost (c D Q W : ℝ) := 2*(D+|Q|+|W|)/tolerance c

theorem simultaneousCost_pos (p : 0 < c) (d : 0 < D) (Q W : ℝ) :
    0 < simultaneousCost c D Q W :=
  div_pos (by positivity) (tolerance_pos p)

theorem bound_scales (p : 0 < δ) (h : δ ≤ 1) (b : 0 < c) (d : 0 < D) (v : 0 < n)
    (x : 0 < m) (u : simultaneousCost c D Q W < n*δ^(N+2))
    (r : simultaneousCost c D Q W < m*δ^N) :
    oscillation D δ n ≤ tolerance c * δ^N ∧
    Q*n⁻¹ + W*m⁻¹ ≤ tolerance c * δ^N := by
  have z := tolerance_pos b
  have g := (div_lt_iff₀ z).mp u
  have e := (div_lt_iff₀ z).mp r
  have s := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.le h
      (Nat.le_add_right N 2)) v.le) z.le
  have a : Q*n⁻¹ ≤ tolerance c*δ^N/2 := by
    rw [←div_eq_mul_inv,div_le_iff₀ v]
    linarith only [g,s,d,abs_nonneg W,le_abs_self Q]
  have y : W*m⁻¹ ≤ tolerance c*δ^N/2 := by
    rw [←div_eq_mul_inv,div_le_iff₀ x]
    linarith only [e,d,abs_nonneg Q,le_abs_self W]
  refine ⟨?_,(add_le_add a y).trans_eq (add_halves _)⟩
  rw [oscillation,←mul_div_assoc,mul_one,div_div,div_le_iff₀ (by positivity)]
  rw [pow_add] at g
  linarith only [g,d,abs_nonneg Q,abs_nonneg W]

theorem tolerance_small (p : 0 < δ) (h : δ ≤ 1) (b : 0 < c) (N : ℕ) :
    7*(tolerance c * δ^N) < 1 ∧
    6*((tolerance c * δ^N+2*1*(14*(tolerance c * δ^N)))*
      (2*1+(tolerance c * δ^N+2*1*(14*(tolerance c * δ^N))))) < c*δ^N/2 := by
  have z := tolerance_pos b
  have a := (mul_le_of_le_one_right z.le (pow_le_one₀ p.le h (n:=N))).trans
    (min_le_left _ (c/2048))
  have g := mul_le_mul_of_nonneg_right (min_le_right (1/64) (c/2048)) (pow_pos p N).le
  change tolerance c*δ^N ≤ _ at a g
  refine ⟨by linarith only [a],?_⟩
  let t := tolerance c * δ^N
  have f : 0 < t := mul_pos z (pow_pos p N)
  have u : 2*1+(t+2*1*(14*t)) ≤ 3 := by unfold t;linarith only [a]
  have m := mul_le_mul_of_nonneg_left u (show 0 ≤ 6*(t+2*1*(14*t)) by positivity)
  unfold t at m f
  linarith only [m,g,f]

#print axioms XuGap.MagneticGrid.Regularity.tolerance
#print axioms XuGap.MagneticGrid.Regularity.tolerance_pos
#print axioms XuGap.MagneticGrid.Regularity.simultaneousCost
#print axioms XuGap.MagneticGrid.Regularity.simultaneousCost_pos
#print axioms XuGap.MagneticGrid.Regularity.bound_scales
#print axioms XuGap.MagneticGrid.Regularity.tolerance_small

end XuGap.MagneticGrid.Regularity
