import ChargeLimit.FreeMatch

/-! Endpoint running of the reference coupling and a matched mass
multiplier give the coefficient in the logarithmic test. Both
trajectory estimates stated here remain physical inputs. -/
noncomputable section
open Filter Paper
open scoped Real Topology
namespace ChargeLimit.Free
open Ordered

def slope : ℝ := 3 / π^2

lemma slope_pos : 0 < slope := by
  unfold slope
  positivity

def Matched (r z : ℕ → ℝ) : Prop :=
  ∃ (β : ℕ → ℝ) (K : ℝ), 0 < K ∧
    Tendsto (fun n => β n / Real.log (r n)⁻¹) atTop (𝓝 slope) ∧
    Tendsto (fun n => r n * z n / β n) atTop (𝓝 K)

variable {r z β : ℕ → ℝ} {K : ℝ} {g : Test} {D : Data}

theorem normalization_limit (hk : 0 < K)
    (hc : Tendsto (fun n => β n / Real.log (r n)⁻¹) atTop (𝓝 slope))
    (hm : Tendsto (fun n => r n * z n / β n) atTop (𝓝 K)) :
    Tendsto (fun n => normalization (r n) (z n)) atTop (𝓝 (slope * K)⁻¹) := by
  refine ((hc.mul hm).inv₀ (mul_pos slope_pos hk).ne').congr' ?_
  filter_upwards [hc.eventually (lt_mem_nhds slope_pos)] with n hn
  have hb : β n ≠ 0 := by intro he; simp [he] at hn
  dsimp only [normalization]
  rw [div_mul_div_comm,mul_comm (Real.log _) (β n),mul_div_mul_left _ _ hb,inv_div]

theorem Comparison.of_matched (h : Comparison D g r z) (hg : Probe g)
    (hm : Matched r z) : SeparatedSD D g := by
  obtain ⟨β,K,hk,hc,hm⟩ := hm
  exact h.separated hg (inv_ne_zero (mul_pos slope_pos hk).ne') (normalization_limit hk hc hm)

end ChargeLimit.Free
