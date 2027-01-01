import ComponentBound.Chart

/-! For the section 19 disk take the radius of every native support cover before choosing the delay. Any prescribed positive exponential reserve suffices. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology
open scoped ENNReal
variable {β : ℂ} {g K R M D u v : ℝ} {n d r : ℕ}
variable {c ε η : ℝ}

def rate (l : ℕ) (c ε M r : ℝ) :=
  27*c^2*(l:ℝ)^4*(2*r+1)^4*(M^(-ε))^2

theorem late (l : ℕ) (c : ℝ) (he : 0 < ε) (ht : 0 < η) :
    ∀ᶠ M : ℝ in atTop, ∀ r : ℝ, 0 ≤ r → r ≤ 2*(Real.log M)^2 →
      rate l c ε M r ≤ η := by
  let b := 27*c^2*(l:ℝ)^4 * 5^4
  have small : Tendsto (fun M : ℝ => b*(Real.log M^8/M^(2*ε))) atTop (𝓝 0) := by
    have t := (isLittleO_log_rpow_rpow_atTop ((8:ℕ):ℝ)
      (show 0 < 2*ε by positivity)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast,mul_zero] using t.const_mul b
  filter_upwards [eventually_gt_atTop 0,Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    small.eventually (ge_mem_nhds ht)] with M hm hl hs
  intro r hr upper
  have h : 2*r+1 ≤ 5*Real.log M^2 := by nlinarith
  refine le_trans ?_ hs
  unfold rate
  calc
    _ ≤ 27*c^2*(l:ℝ)^4*(5*Real.log M^2)^4*(M^(-ε))^2 := by gcongr
    _ = b*(Real.log M^8/M^(2*ε)) := by
      rw [Real.rpow_neg hm.le,show 2*ε= ε*((2:ℕ):ℝ) by norm_num; ring,
        Real.rpow_mul_natCast hm.le]
      unfold b
      ring

theorem phase_cost {b : ℝ} (l d w k : ℕ)
    (hm : 0 < M) (hc : 0 ≤ c) (low : M/3 ≤ β.re) (dist : ‖β-(b:ℂ)‖ ≤ c*M^(1-ε))
    (size : (d:ℝ)+3*w ≤ 12*(l:ℝ)^4*(2*u+1)^4*k) :
    Real.exp ((β.im/β.re)^2/4*((d:ℝ)+3*w)) ≤ Real.exp (rate l c ε M u*k) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (disk hm hc low dist) 2
  rw [sq_abs] at h
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul (div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 4 by norm_num))
    size (by positivity) (by positivity)).trans_eq ?_
  unfold rate
  ring

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.rate
#print axioms XuGap.ComponentBound.late
#print axioms XuGap.ComponentBound.phase_cost
