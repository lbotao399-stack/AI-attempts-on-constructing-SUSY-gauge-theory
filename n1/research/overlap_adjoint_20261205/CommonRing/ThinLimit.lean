import CommonRing.ThinScale

/-! One moving free detector of the projected field is enough. Its inverse change of units may lose the full half power and both epsilon losses. -/
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000

variable {D : Type*} {l : Filter D} {M : D → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem detector_lower (hM : Tendsto M l atTop) (x : D → E)
    (L : D → E →ₗ[ℂ] ℂ) {C : ℝ} (hc : 0 < C)
    (cost : ∀ᶠ n in l, ∀ w, ‖L n w‖ ≤ C * M n ^ ((52:ℝ)/100) * ‖w‖)
    {z : ℂ} (hz : z ≠ 0) (limit : Tendsto (fun n => L n (x n)) l (𝓝 z)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in l, c * M n ^ ((-52:ℝ)/100) ≤ ‖x n‖ := by
  have hp := half_pos (norm_pos_iff.mpr hz)
  refine ⟨(‖z‖/2)/C,div_pos hp hc,?_⟩
  filter_upwards [hM.eventually (eventually_gt_atTop 0), cost,
    limit.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hz)))] with n hn hL h
  rw [show (-52:ℝ)/100 = -(52/100) by norm_num,Real.rpow_neg hn.le,
    ← div_eq_mul_inv,div_le_iff₀ (by positivity),div_le_iff₀ hc]
  exact (h.le.trans (hL _)).trans_eq (by ring)

def shellCoefficient (M : D → ℝ) (phase b f : D → ℂ) (n : D) : ℂ :=
  ((M n * M n ^ ((1:ℝ)/2):ℝ):ℂ) * phase n * b n * f n

theorem signal_not_small [NeBot l] (hM : Tendsto M l atTop) (x : D → E)
    (phase b f : D → ℂ) (unit : ∀ᶠ n in l, ‖phase n‖ = 1)
    {b₀ f₀ c : ℝ} (hb : 0 < b₀) (hf : 0 < f₀) (hc : 0 < c)
    (h1 : ∀ᶠ n in l, b₀ * M n ^ ((-2:ℝ)/100) ≤ ‖b n‖)
    (h2 : ∀ᶠ n in l, f₀ * M n ^ ((-102:ℝ)/100) ≤ ‖f n‖)
    (h3 : ∀ᶠ n in l, c * M n ^ ((-52:ℝ)/100) ≤ ‖x n‖) :
    ¬ Tendsto (fun n => ((M n ^ ((6:ℝ)/100):ℝ):ℂ) •
      shellCoefficient M phase b f n • x n) l (𝓝 0) := by
  intro h
  have t := h.norm
  rw [norm_zero] at t
  apply not_le.mpr (mul_pos (mul_pos hb hf) hc)
  refine ge_of_tendsto t ?_
  filter_upwards [hM.eventually (eventually_gt_atTop 0),unit,h1,h2,h3] with n hn hu h1' h2' h3'
  exact thin_scale_lower _ hn (phase n) (b n) (f n) hu (x n) b₀ f₀ c hf.le hc.le h1' h2' h3'

#print axioms XuGap.NativeSchwartz.detector_lower
#print axioms XuGap.NativeSchwartz.shellCoefficient
#print axioms XuGap.NativeSchwartz.signal_not_small
end XuGap.NativeSchwartz
