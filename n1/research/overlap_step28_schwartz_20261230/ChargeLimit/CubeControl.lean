import ChargeLimit.CubeDistance

/-! A single continuous Schwartz seminorm controls both the local
mesh error and the missing tail. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap NNReal
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}


variable {d j : ℕ}

def bound (k d j : ℕ) : Seminorm ℂ 𝓢(Points k,ℂ) :=
  (2 ^ (d+j) : ℝ≥0) • ((Finset.Iic (d+j,1)).sup
    fun m => SchwartzMap.seminorm ℂ m.1 m.2)

lemma value_bound (d j : ℕ) (f : 𝓢(Points k,ℂ)) (x : Points k) :
    (1 + ‖x‖)^(d+j) * ‖f x‖ ≤ bound k d j f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(d+j,1))
    (k:=d+j) (n:=0) le_rfl (by simp) f x
  simpa [bound,NNReal.smul_def] using h

lemma derivative_bound (d j : ℕ) (f : 𝓢(Points k,ℂ)) (x : Points k) :
    (1 + ‖x‖)^d * ‖fderiv ℝ f x‖ ≤ bound k d j f := by
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℂ) (m:=(d+j,1))
    (k:=d) (n:=1) (by simp) le_rfl f x
  rw [norm_iteratedFDeriv_one] at h
  simpa [bound,NNReal.smul_def] using h

theorem variation (d j : ℕ) (f : 𝓢(Points k,ℂ)) {x z : Points k}
    (ha : 0 < a) (hu : a ≤ 1) (h : dist x z ≤ 2*a) :
    (1+‖x‖)^d * ‖f z - f x‖ ≤ 3^d * bound k d j f * (2*a) := by
  have hk : 0 ≤ bound k d j f := le_trans (by positivity) (value_bound d j f x)
  have hx : 0 < (1+‖x‖)^d := by positivity
  have hd (y : Points k) (hy : y ∈ Metric.closedBall x (2*a)) :
      ‖fderiv ℝ f y‖ ≤ 3^d * bound k d j f / (1+‖x‖)^d := by
    rw [Metric.mem_closedBall,dist_comm] at hy
    have hxy : 1+‖x‖ ≤ 3*(1+‖y‖) := by
      have he := dist_triangle x y 0
      rw [dist_zero_right,dist_zero_right] at he
      linarith [norm_nonneg y]
    rw [le_div_iff₀ hx,mul_comm]
    calc
      _ ≤ (3*(1+‖y‖))^d * ‖fderiv ℝ f y‖ := by gcongr
      _ ≤ _ := by rw [mul_pow,mul_assoc]; gcongr; exact derivative_bound d j f y
  have hv := (convex_closedBall x (2*a)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => f.differentiable y) hd (Metric.mem_closedBall_self (by positivity))
    (Metric.mem_closedBall.mpr (dist_comm z x ▸ h : dist z x ≤ 2*a))
  rw [← dist_eq_norm z x,dist_comm z x] at hv
  rw [mul_comm ((1+‖x‖)^d),← le_div_iff₀ hx,← div_mul_eq_mul_div]
  exact hv.trans (mul_le_mul_of_nonneg_left h (by positivity))

end ChargeLimit.Cubes
