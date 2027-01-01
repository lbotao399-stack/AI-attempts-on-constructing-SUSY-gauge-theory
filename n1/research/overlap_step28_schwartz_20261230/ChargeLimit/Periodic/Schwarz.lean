import ChargeLimit.Periodic.GradientBound

/-! A matrix-valued Cauchy estimate in operator norm. Constants do not involve the number of entries. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq J] [DecidableEq L] {n K M R : ℝ} {t : ℂ}
  {A B : ℂ → Mat I J} {C : ℂ → Mat J L} {D : ℂ → Mat I I}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E}

structure UniformDisk (f : ℂ → E) (K : ℝ) : Prop where
  hol : DifferentiableOn ℂ f (ball 0 1)
  bounded : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ K

lemma UniformDisk.slope (hf : UniformDisk f K) : UniformDisk (dslope f 0) (2*K) := by
  have hh : ball (0:ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds _ zero_lt_one
  refine ⟨(Complex.differentiableOn_dslope hh).mpr hf.hol,fun z hz => ?_⟩
  have hu : MapsTo f (ball 0 1) (closedBall (f 0) (2*K)) := by
    intro t ht
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf.bounded t (mem_ball_zero_iff.mp ht))
      (hf.bounded 0 (by simp)))
  simpa using Complex.norm_dslope_le_div_of_mapsTo_ball hf.hol hu (mem_ball_zero_iff.mpr hz)

lemma UniformDisk.change (hf : UniformDisk f K) (ht : ‖t‖ < 1) :
    ‖f t - f 0‖ ≤ (2*K) * ‖t‖ := by
  rw [← sub_smul_dslope f 0 t,sub_zero,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf.slope.bounded t ht) (norm_nonneg _)

theorem UniformDisk.second (hf : UniformDisk f K) (ht : ‖t‖ < 1) :
    ‖f t - f 0 - t • deriv f 0‖ ≤ (4*K) * ‖t‖^2 := by
  rw [← sub_smul_dslope f 0 t,sub_zero,← dslope_same f 0,← smul_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_left (hf.slope.change ht) (norm_nonneg _)).trans_eq (by ring)

end ChargeLimit.VectorLoop.WindowBound
