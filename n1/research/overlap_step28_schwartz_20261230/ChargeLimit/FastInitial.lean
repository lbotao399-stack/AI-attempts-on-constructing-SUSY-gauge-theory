import ChargeLimit.FastShift

/-! Start the derivative induction with a bound independent of the
number of sites. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

lemma integral_le_mass {g : Points k → ℂ}
    (h : ∀ x, (1+‖x‖)^degree k * ‖g x‖ ≤ K) :
    ‖∫ x, g x‖ ≤ K * mass k := by
  rw [mass,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((decay_integrable _).const_mul _)
    (Eventually.of_forall fun x => ?_)
  rw [decay,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact h x

lemma Controls.lower (h : Controls (d+j) m f K) : Controls d m f K := by
  intro n hn x
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (h _ hn x)
  exact pow_le_pow_right₀ (by simp) (Nat.le_add_right _ _)

lemma offset_norm (N : ℕ+) (ha : 0 < a) (ha' : a ≤ 1) (hu : ‖u‖ ≤ R)
    (hf : Controls (degree k) m f K) :
    ‖offset N a f u‖ ≤ ((1+(R+2))^degree k * K) * mass k := by
  have hR := (norm_nonneg u).trans hu
  have hk := hf.nonneg
  rw [offset,quadrature,← step_integral ha]
  apply integral_le_mass
  intro x
  by_cases h : ∃ z : Fin k → Lattice N, x ∈ cell a (sample a z)
  · obtain ⟨z,hz⟩ := h
    rw [step_value ha _ hz,Function.comp_apply]
    apply hf.local_bound (by positivity)
    refine (dist_triangle x (sample a z) (sample a z+u)).trans ?_
    rw [dist_comm (sample a z),dist_eq_norm (sample a z+u),add_sub_cancel_left]
    linarith [cell_dist ha hz]
  push Not at h
  rw [step_zero a _ h,norm_zero,mul_zero]
  positivity

lemma initial (N : ℕ+) (ha : 0 < a) (ha' : a ≤ 1) (hu : ‖u‖ ≤ R)
    (hf : Controls (degree k+j) m f K) :
    ‖offset N a f u - ∫ x, f x‖ ≤
      ((1+(R+2))^degree k + 1) * K * mass k := by
  refine (norm_sub_le _ _).trans ((add_le_add
    (offset_norm N ha ha' hu hf.lower) (integral_le_mass hf.lower.value)).trans_eq ?_)
  ring

end ChargeLimit.Cubes
