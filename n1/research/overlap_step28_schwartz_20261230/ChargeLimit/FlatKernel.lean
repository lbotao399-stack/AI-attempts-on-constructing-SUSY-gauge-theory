import ChargeLimit.FlatWindow

/-! The odd-word sum kernel. It can be singular anywhere in a
bounded spatial set on the zero-time slice. Only a global power
away from that slice and one far time jet are used. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Flat
open VacuumSign
variable {K n m p : ℕ} {s t h R J C D L M ρ : ℝ}
variable {A B U : ℝ → ℝ → ℝ} {f g P : ℝ → ℝ}
variable {φ ψ χ ζ : Profile} {j g₄ G : Current}

structure WordKernel (j : Current) (K m : ℕ) (ρ C D : ℝ) : Prop where
  near_cost : 0 ≤ C
  far_cost : 0 ≤ D
  start : ∀ z, j 0 z = 0
  cont : PositiveContinuous j
  power : ∀ h ∈ Ioc (0:ℝ) 1, ∀ t, h ≤ t → ∀ z, |j t z| ≤ C*h⁻¹^K
  far : ∀ z, ρ ≤ ‖z‖ → Jet m (fun t => j t z) (Icc 0 m) D

def nearBall (ρ : ℝ) := Metric.closedBall (0:Space) ρ

namespace WordKernel
variable (d : WordKernel j K m ρ C D)
include d

lemma slice (ht : 0 ≤ t) : Continuous (j t) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,show j 0 = (fun _ => 0) from funext d.start]
    exact continuous_const
  exact d.cont.slice h

lemma tail (hc : Continuous χ) (hk : HasCompactSupport χ) :
    Tail (read χ j) := by
  refine ⟨C*mass χ,fun t ht => (le_abs_self _).trans
    (slice_bound ⟨hc,hk⟩ fun z => ?_)⟩
  simpa using d.power 1 ⟨zero_lt_one,le_rfl⟩ t ht z

lemma near_delta (hh : h ∈ Ioc (0:ℝ) 1) (z : Space) :
    |Δ m h (fun t => j t z) 0| ≤ (2^m-1) * (C*h⁻¹^K) := by
  have he := predict_bound (f:=fun t => j t z) (n:=m) hh.1.le
    (fun t ht => d.power h hh t ht.1 z)
  simpa only [predict,d.start,zero_sub,abs_neg] using he

lemma far_delta (hh : h ∈ Ioc (0:ℝ) 1) {z : Space} (hz : ρ ≤ ‖z‖) :
    |Δ m h (fun t => j t z) 0| ≤ D*h^m := by
  refine ((d.far z hz).mono ?_).remainder hh.1.le
  rw [zero_add]
  exact Icc_subset_Icc_right (mul_le_of_le_one_right (by positivity) hh.2)

theorem point (hh : h ∈ Ioc (0:ℝ) 1) (hb : ∀ z, |χ z| ≤ L) (z : Space) :
    |Δ m h (fun t => χ z * j t z) 0| ≤
      (nearBall ρ).indicator (fun _ => L*((2^m-1)*(C*h⁻¹^K))) z + |χ z| * (D*h^m) := by
  rw [diff_factor (χ z) m h (fun t => j t z),abs_mul]
  by_cases hz : z ∈ nearBall ρ
  · rw [indicator_of_mem hz]
    have hd := d.far_cost
    have hp := hh.1
    exact (mul_le_mul (hb z) (d.near_delta hh z) (abs_nonneg _)
      ((abs_nonneg _).trans (hb z))).trans (le_add_of_nonneg_right (by positivity))
  · rw [indicator_of_notMem hz,zero_add]
    simp only [nearBall,Metric.mem_closedBall,dist_zero_right,not_le] at hz
    exact mul_le_mul_of_nonneg_left (d.far_delta hh hz.le) (abs_nonneg _)

end WordKernel
end ChargeLimit.Flat
