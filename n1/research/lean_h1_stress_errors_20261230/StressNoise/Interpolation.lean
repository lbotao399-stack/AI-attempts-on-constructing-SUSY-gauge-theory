import Calibration.Curve

/-! Condition number of three readings on a symmetric interval. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

structure Triple where
  first : ℝ
  second : ℝ
  third : ℝ

def fit (u : Triple) : Curve := Calibration.interpolate u.first u.second u.third

def accurate (u : Triple) (q : Curve) (δ : ℝ) : Prop :=
  |u.first - quad q 1| ≤ δ ∧ |u.second - quad q 2| ≤ δ ∧ |u.third - quad q 3| ≤ δ

def gain (k : ℝ) : ℝ := 2*k^2 + 8*k + 7

theorem gain_pos {k : ℝ} (hk : 0 ≤ k) : 0 < gain k := by
  unfold gain
  positivity

theorem lagrange (u : Triple) (x : ℝ) :
    quad (fit u) x =
      ((x-2)*(x-3)*u.first)/2 + (x-1)*(3-x)*u.second + ((x-1)*(x-2)*u.third)/2 := by
  unfold quad fit Calibration.interpolate
  ring

theorem lagrange_diff (u : Triple) (q : Curve) (x : ℝ) :
    quad (fit u) x - quad q x =
      ((x-2)*(x-3)*(u.first-quad q 1))/2 + (x-1)*(3-x)*(u.second-quad q 2) +
      ((x-1)*(x-2)*(u.third-quad q 3))/2 := by
  rw [lagrange]
  unfold quad
  ring

theorem interval_factor {x k d : ℝ} (hx : |x| ≤ k) (hd : 0 ≤ d) :
    |x-d| ≤ k+d := by
  apply abs_le.mpr
  exact ⟨by linarith [abs_le.mp hx |>.1], by linarith [abs_le.mp hx |>.2]⟩

theorem interpolation {u : Triple} {q : Curve} {δ x k : ℝ} (h : accurate u q δ)
    (hx : |x| ≤ k) : |quad (fit u) x - quad q x| ≤ gain k * δ := by
  have hk := (abs_nonneg _).trans hx
  have ha := interval_factor hx (show (0:ℝ) ≤ 1 by norm_num)
  have hb := interval_factor hx (show (0:ℝ) ≤ 2 by norm_num)
  have hc := interval_factor hx (show (0:ℝ) ≤ 3 by norm_num)
  have hd : 0 ≤ δ := (abs_nonneg _).trans h.1
  rw [lagrange_diff]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_div,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),abs_sub_comm (3:ℝ) x]
  calc
    _ ≤ (k+2)*(k+3)*δ/2 + (k+1)*(k+3)*δ + (k+1)*(k+2)*δ/2 := by
      obtain ⟨h₁,h₂,h₃⟩ := h
      gcongr
    _ = gain k * δ := by unfold gain; ring

#print axioms XuGap.StressNoise.Triple
#print axioms XuGap.StressNoise.fit
#print axioms XuGap.StressNoise.accurate
#print axioms XuGap.StressNoise.gain
#print axioms XuGap.StressNoise.gain_pos
#print axioms XuGap.StressNoise.lagrange
#print axioms XuGap.StressNoise.lagrange_diff
#print axioms XuGap.StressNoise.interval_factor
#print axioms XuGap.StressNoise.interpolation

end XuGap.StressNoise
