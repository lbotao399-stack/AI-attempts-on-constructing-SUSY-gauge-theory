import ChargeLimit.DiskDivide
import ChargeLimit.RootKernel

/-! Pay one zero by one square-root singularity. The exponential
weights form a convex combination, so the integral bound does not
grow with the number of zeros. -/
noncomputable section
open Filter Set MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Selection
namespace Disk
variable {a b R M x y : ℝ} {c w z : ℂ} {f g : ℂ → ℂ}

lemma cost_remove (hr : 0 < R) (hf : f w = 0) (hx : x ≠ w.re)
    (hg : remove R w f x ≠ 0) :
    f x ≠ 0 ∧ loss M f x ≤ loss M (remove R w f) x +
      (Real.log (9*R) - Real.log |x-w.re|) := by
  have hq : (x:ℂ) ≠ w := fun he => hx (by simpa using congrArg Complex.re he)
  have hp := norm_pos_iff.mpr hg
  have he := remove_norm hr hf hq
  have hn : f x ≠ 0 := by
    intro hz
    simp [he,hz] at hp
  have ha := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hu : |x-w.re| ≤ ‖(x:ℂ)-w‖ := by simpa using Complex.abs_re_le_norm ((x:ℂ)-w)
  have hb : ‖remove R w f x‖ ≤ 9*R * ‖f x‖ / |x-w.re| := by
    rw [he]
    apply (div_le_div_iff₀ (ha.trans_le hu) ha).mpr
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      hu ha.le (by positivity)
  have hl := Real.log_le_log hp hb
  rw [Real.log_div (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hn)) ha.ne',
    Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hn)] at hl
  refine ⟨hn,?_⟩
  unfold loss
  linarith

def prior (n : ℕ) := ((n:ℝ)+1) / (n+1+1:ℝ)
def fresh (n : ℕ) := 1 / (n+1+1:ℝ)

lemma prior_pos (n : ℕ) : 0 < prior n := by unfold prior; positivity
lemma fresh_pos (n : ℕ) : 0 < fresh n := by unfold fresh; positivity

lemma split (n : ℕ) : prior n + fresh n = 1 := by
  rw [prior,fresh,← add_div,div_self (by positivity)]

lemma combine (n : ℕ) (x y : ℝ) :
    Real.exp ((x+y) / (2*((↑(n+1):ℝ)+1))) ≤
    prior n * Real.exp (x/(2*((n:ℝ)+1))) + fresh n * Real.exp (y/2) := by
  have he := convexOn_exp.2 (mem_univ (x/(2*((n:ℝ)+1)))) (mem_univ (y/2))
    (prior_pos n).le (fresh_pos n).le (split n)
  simp only [smul_eq_mul] at he
  refine le_trans (Real.exp_monotone (le_of_eq ?_)) he
  rw [Nat.cast_add,Nat.cast_one,prior,fresh]
  field_simp

def moment (M : ℝ) (f : ℂ → ℂ) (n : ℕ) (x : ℝ) :=
  Real.exp (loss M f x / (2*((n:ℝ)+1)))

lemma mix (n : ℕ) (hr : 0 < R) (hf : f w = 0) (hx : x ≠ w.re)
    (hg : remove R w f x ≠ 0) :
    moment M f (n+1) x ≤ prior n * moment M (remove R w f) n x +
      fresh n * kernel (9*R) w.re x := by
  rw [kernel_formula (by positivity) hx]
  exact (Real.exp_monotone (div_le_div_of_nonneg_right
    (cost_remove (M:=M) hr hf hx hg).2 (by positivity))).trans (combine n _ _)

end Disk
end ChargeLimit.Selection
