import StressNoise.Box
import StressNoise.Interpolation

/-! Stability of the finite minimization, uniform in the shape of the quadratic. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.StressNoise

set_option maxHeartbeats 600000

open XuGap.VacuumStress Calibration

theorem lowest_close {u : Triple} {p : Curve} {δ k : ℝ}
    (h : accurate u p δ) (hk : 0 ≤ k) :
    |lowest (fit u) k - lowest p k| ≤ gain k * δ := by
  obtain ⟨x,hx,ex⟩ := realized (fit u) hk
  obtain ⟨y,hy,ey⟩ := realized p hk
  apply abs_le.mpr
  constructor
  · rw [ex]
    exact (abs_le.mp (interpolation h hx)).1.trans
      (sub_le_sub_left (lowest_le p hx) _)
  · rw [ey]
    exact (sub_le_sub (lowest_le (fit u) hy) le_rfl).trans
      (abs_le.mp (interpolation h hy)).2

def clamp (z : ℝ) : ℝ := min 1 (max 0 z)

theorem clamp_mem (z : ℝ) : clamp z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clamp_close (x y : ℝ) : |clamp x - clamp y| ≤ |x-y| := by
  unfold clamp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ le_rfl)
    simp

def score (k : ℝ) (u : Triple) : ℝ := clamp (lowest (fit u) k / gain k)

def target (k : ℝ) (p : Curve) : ℝ := clamp (lowest p k / gain k)

theorem score_close {u : Triple} {p : Curve} {δ k : ℝ} (h : accurate u p δ)
    (hk : 0 ≤ k) : |score k u - target k p| ≤ δ := by
  refine (clamp_close _ _).trans ?_
  rw [← sub_div,abs_div,abs_of_pos (gain_pos hk),div_le_iff₀' (gain_pos hk)]
  exact lowest_close h hk

#print axioms XuGap.StressNoise.lowest_close
#print axioms XuGap.StressNoise.clamp
#print axioms XuGap.StressNoise.clamp_mem
#print axioms XuGap.StressNoise.clamp_close
#print axioms XuGap.StressNoise.score
#print axioms XuGap.StressNoise.target
#print axioms XuGap.StressNoise.score_close

end XuGap.StressNoise
