import ChargeLimit.DiskHarnack
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A disk with a known upper bound and one nonzero central value.
The radius reserved for testing is one third of the outer radius. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Selection
namespace Disk
variable {a b R M x y : ℝ} {c w z : ℂ} {f g : ℂ → ℂ}
open InnerProductSpace

def loss (M : ℝ) (f : ℂ → ℂ) (z : ℂ) := M - Real.log ‖f z‖
def gain := Real.log (5/4)

lemma gain_pos : 0 < gain := Real.log_pos (by norm_num)
lemma gain_le : gain ≤ 1/4 := by
  unfold gain
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]

structure Cap (c : ℂ) (R M : ℝ) (f : ℂ → ℂ) : Prop where
  radius : 0 < R
  analytic : DifferentiableOn ℂ f (closedBall c (9*R))
  bound : ∀ z ∈ closedBall c (9*R), ‖f z‖ ≤ Real.exp M
  center : f c ≠ 0

namespace Cap
variable (h : Cap c R M f)
include h

lemma nonnegative (hz : z ∈ closedBall c (9*R)) (hn : f z ≠ 0) :
    0 ≤ loss M f z := by
  have he := Real.log_le_log (norm_pos_iff.mpr hn) (h.bound z hz)
  rw [Real.log_exp] at he
  exact sub_nonneg.mpr he

lemma base : 0 ≤ loss M f c :=
  h.nonnegative (mem_closedBall_self (by linarith [h.radius])) h.center

lemma inner : closedBall c (4*R) ⊆ ball c (9*R) :=
  closedBall_subset_ball (by linarith [h.radius])

lemma no_zeros (hn : ∀ z ∈ closedBall c (4*R), f z ≠ 0) (hz : ‖z-c‖ ≤ 3*R) :
    loss M f z ≤ 7 * loss M f c := by
  have ha := (h.analytic.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
  have hv : HarmonicOnNhd (loss M f) (closedBall c (4*R)) := fun w hw =>
    (harmonicAt_const M).sub ((ha w (h.inner hw)).harmonicAt_log_norm (hn w hw))
  exact harmonic_bound h.radius hv (fun w hw =>
    h.nonnegative (ball_subset_closedBall (h.inner (sphere_subset_closedBall hw)))
      (hn w (sphere_subset_closedBall hw))) hz

lemma terminal {n : ℕ} (hb : loss M f c ≤ (n:ℝ)*gain)
    (hn : ∀ z ∈ closedBall c (4*R), f z ≠ 0) (hz : ‖z-c‖ ≤ 3*R) :
    Real.exp (loss M f z / (2*((n:ℝ)+1))) ≤ 3 := by
  refine (Real.exp_monotone ?_).trans Real.exp_one_lt_three.le
  apply (div_le_iff₀ (by positivity)).mpr
  have hu := mul_le_mul_of_nonneg_left gain_le (Nat.cast_nonneg n)
  linarith only [hb,hu,h.no_zeros hn hz,Nat.cast_nonneg (α:=ℝ) n]

end Cap
end Disk
end ChargeLimit.Selection
