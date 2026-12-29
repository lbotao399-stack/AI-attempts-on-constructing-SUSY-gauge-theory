import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CommonSea
set_option maxHeartbeats 1000000


open Filter Topology

theorem absorb_transport {c u C : ℝ} (h : 0 < c) (hu : 0 ≤ u)
    (b : (C+1)/c ≤ u) : C*u-c*u^2 ≤ -u := by
  have a := (div_le_iff₀ h).mp b
  nlinarith [mul_le_mul_of_nonneg_right a hu]

theorem damping_limit {c : ℝ} (h : 0 < c) (C : ℝ) :
    Tendsto (fun u : ℝ => Real.exp (C*u-c*u^2)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.2
  intro b
  filter_upwards [eventually_ge_atTop (0:ℝ), eventually_ge_atTop ((C+1)/c),
    eventually_ge_atTop (-b)] with u hu ha hb
  exact (absorb_transport h hu ha).trans (by linarith)

theorem exponent_split (n θ : ℝ) (hn : 0 ≤ n) :
    n^(θ/2) = (n^(θ/4))^2 := by
  rw [← Real.rpow_mul_natCast hn, show θ/4*(2:ℕ) = θ/2 by norm_num; ring]

theorem common_decay {θ c : ℝ} (ht : 0 < θ) (hc : 0 < c) (C : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (C*(n:ℝ)^(θ/4)) * Real.exp (-(c*(n:ℝ)^(θ/2))))
      atTop (𝓝 0) := by
  have p : Tendsto (fun n : ℕ => (n:ℝ)^(θ/4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < θ/4)).comp tendsto_natCast_atTop_atTop
  refine ((damping_limit hc C).comp p).congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply]
  rw [← Real.exp_add, exponent_split n θ (by positivity), sub_eq_add_neg]

theorem dominated_decay {θ c C : ℝ} {p : ℕ → ℝ} (ht : 0 < θ) (hc : 0 < c)
    (h : ∀ᶠ n in atTop, |p n| ≤ Real.exp (C*(n:ℝ)^(θ/4))*Real.exp (-(c*(n:ℝ)^(θ/2)))) :
    Tendsto p atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (common_decay ht hc C)
  simpa only [Real.norm_eq_abs] using h

#print axioms Overlap.CommonSea.absorb_transport
#print axioms Overlap.CommonSea.damping_limit
#print axioms Overlap.CommonSea.exponent_split
#print axioms Overlap.CommonSea.common_decay
#print axioms Overlap.CommonSea.dominated_decay

end Overlap.CommonSea
