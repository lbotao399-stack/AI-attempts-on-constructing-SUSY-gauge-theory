import ChargeLimit.CubeControl
import ChargeLimit.CubeSum
import ChargeLimit.CubeCoverage

/-! Uniform pointwise comparison with the actual finite lattice grid,
including every edge of the centered fundamental domain. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}


def meshError (N : ℕ+) (a : ℝ) (d j : ℕ) : ℝ :=
  3^d * (2*a) + (2 / ((N:ℝ)*a))^j

lemma bound_nonneg (d j : ℕ) (f : 𝓢(Points k,ℂ)) : 0 ≤ bound k d j f :=
  le_trans (by positivity) (value_bound d j f 0)

theorem uncovered (N : ℕ+) (d j : ℕ) (f : 𝓢(Points k,ℂ))
    (ha : 0 < a) (hu : a ≤ 1) {x : Points k} (h : (N:ℝ)*a ≤ 2*(‖x‖+a)) :
    (1+‖x‖)^d * ‖f x‖ ≤ (2 / ((N:ℝ)*a))^j * bound k d j f := by
  have hl : 0 < (N:ℝ)*a := by positivity
  have hb := value_bound d j f x
  rw [pow_add,mul_comm ((1+‖x‖)^d),mul_assoc] at hb
  have e : 1 ≤ (2 / ((N:ℝ)*a)) * (1+‖x‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith
  calc
    _ ≤ ((2 / ((N:ℝ)*a)) * (1+‖x‖))^j * ((1+‖x‖)^d * ‖f x‖) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ e)
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem pointwise (N : ℕ+) (d j : ℕ) (f : 𝓢(Points k,ℂ))
    (ha : 0 < a) (hu : a ≤ 1) (x : Points k) :
    (1+‖x‖)^d * ‖step (N:=N) a (f ∘ sample a) x - f x‖ ≤
      meshError N a d j * bound k d j f := by
  have hb := bound_nonneg d j f
  rw [meshError,add_mul]
  by_cases h : ∃ z : Fin k → Lattice N, x ∈ cell a (sample a z)
  · obtain ⟨z,hz⟩ := h
    rw [step_value ha _ hz,Function.comp_apply,mul_right_comm (3^d)]
    exact (variation d j f ha hu (cell_dist ha hz)).trans (le_add_of_nonneg_right (by positivity))
  push Not at h
  rw [step_zero a _ h,zero_sub,norm_neg]
  have he : (N:ℝ)*a ≤ 2*(‖x‖+a) := le_of_not_gt fun e => h _ (cover ha e)
  exact (uncovered N d j f ha hu he).trans (le_add_of_nonneg_left (by positivity))

end ChargeLimit.Cubes
