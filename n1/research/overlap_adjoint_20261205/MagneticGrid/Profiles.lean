import GridReads
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Support

/-!
# Two fixed smooth separated probes

The two profiles differ by a half turn. Their closed supports are
separated. Each is identically one on at least one quarter turn
from an arbitrary starting point.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Real Function
open scoped ContDiff

def gate (x : ℝ) : ℝ := smoothTransition (4*x-1)

def profile (t : ℝ) : ℝ := gate (cos t)

theorem profile_unit (t : ℝ) : 0 ≤ profile t ∧ profile t ≤ 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem profile_smooth : ContDiff ℝ ∞ profile := by
  exact smoothTransition.contDiff.comp ((contDiff_const.mul Real.contDiff_cos).sub contDiff_const)

theorem profile_separation : Disjoint (tsupport profile) (tsupport (fun x => profile (x+π))) := by
  have h (f : ℝ → ℝ) (hf : Continuous f) : tsupport (fun t => gate (f t)) ⊆ {t | 1 ≤ 4*f t} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_const.mul hf))
    intro t ht
    change gate (f t) ≠ 0 at ht
    change 1 ≤ 4*f t
    by_contra! e
    exact ht (smoothTransition.zero_of_nonpos (by linarith))
  apply Set.disjoint_left.mpr
  intro x hx hy
  have a : 1 ≤ 4 * cos x := h _ continuous_cos hx
  have b : 1 ≤ 4 * cos (x+π) := h (fun t => cos (t+π))
    (continuous_cos.comp (continuous_id.add continuous_const)) hy
  rw [cos_add_pi] at b
  linarith

theorem quarter_sum (t : ℝ) :
    1 ≤ profile t + profile (t + π/2) + profile (t + π/2 + π/2) +
       profile (t + π/2 + π/2 + π/2) := by
  simp only [profile, cos_add_pi_div_two, sin_add_pi_div_two, neg_neg]
  have high (x : ℝ) (h : 1/2 ≤ x) : gate x = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  have low (x : ℝ) : 0 ≤ gate x := smoothTransition.nonneg _
  have hc := low (cos t)
  have hnc := low (-cos t)
  have hs := low (sin t)
  have hns := low (-sin t)
  by_cases c : 1/2 ≤ cos t
  · linarith [high _ c]
  by_cases d : 1/2 ≤ -cos t
  · linarith [high _ d]
  by_cases a : 1/2 ≤ sin t
  · linarith [high _ a]
  by_cases b : 1/2 ≤ -sin t
  · linarith [high _ b]
  push_neg at c d a b
  nlinarith [sin_sq_add_cos_sq t,
    mul_pos (sub_pos.mpr c) (sub_pos.mpr d), mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]

variable {ι : Type*}

theorem quarter_cover (σ : Equiv.Perm ι) (k : ℕ) (angle : ι → ℝ)
    (phase : ∀ i t, profile (angle ((σ : ι → ι)^[k] i) + t) =
                       profile (angle i + (π/2+t))) (r : ℝ) :
    covers σ k (fun i => profile (angle i + r)) := by
  intro i
  simp only [show (3:ℕ)*k = k + 2*k by omega, show (2:ℕ)*k = k + k by omega,
    iterate_add_apply, phase]
  convert quarter_sum (angle i + r) using 1
  ring_nf

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.profile_unit
#print axioms XuGap.MagneticGrid.profile_smooth
#print axioms XuGap.MagneticGrid.profile_separation
#print axioms XuGap.MagneticGrid.quarter_sum
#print axioms XuGap.MagneticGrid.quarter_cover
