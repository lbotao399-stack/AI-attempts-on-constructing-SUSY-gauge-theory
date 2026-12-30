import XuGap.SeaGrid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# A polynomial limit for whole projectors, including collisions

On a squared spectral value y the k-th power acts by
(1 - (y-x)^2)^k. The convergence is pointwise, with no separation
hypothesis and no claim of uniform convergence as levels coalesce.
-/

noncomputable section
open scoped Matrix BigOperators
open Filter Topology Finset
namespace XuGap.Measured.Sea

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ}
    (H : Heights A) (x y : ℝ)

def peak (A : Matrix I I ℂ) (x : ℝ) := 1 - (level A x)^2

theorem shift_space : level A x * H.P y = ((y-x:ℝ):ℂ) • H.P y := by
  rw [level,sub_mul,Algebra.smul_mul_assoc,one_mul,level_right (H.fibre y),
    Complex.ofReal_sub,sub_smul]

theorem peak_space : peak A x * H.P y = ((1-(y-x)^2:ℝ):ℂ) • H.P y := by
  rw [peak,sub_mul,one_mul,sq,mul_assoc,shift_space H x y,Algebra.mul_smul_comm,
    shift_space H x y,smul_smul,Complex.ofReal_sub 1 ((y-x)^2),Complex.ofReal_one,
    Complex.ofReal_pow,sq,sub_smul,one_smul]

theorem peak_power (k : ℕ) :
    (peak A x)^k * H.P y = (((1-(y-x)^2)^k:ℝ):ℂ) • H.P y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_assoc,peak_space H,Algebra.mul_smul_comm,ih,smul_smul,
      pow_succ (1-(y-x)^2) k,Complex.ofReal_mul,mul_comm]

theorem value_limit (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) (h : y ≠ x) :
    Tendsto (fun k : ℕ => (1-(y-x)^2)^k) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · have h₁ : 0 ≤ 1-(y-x) := by linarith [hy.2,hx.1]
    have h₂ : 0 ≤ 1+(y-x) := by linarith [hy.1,hx.2]
    nlinarith [mul_nonneg h₁ h₂]
  · exact sub_lt_self _ (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

theorem peak_term (hx : 0 ≤ x ∧ x ≤ 1) (hy : y ∈ H.points) :
    Tendsto (fun k : ℕ => (peak A x)^k * H.P y) atTop
      (𝓝 (if y = x then H.P y else 0)) := by
  simp only [peak_power H]
  by_cases h : y = x
  · subst y
    simp
  · rw [if_neg h]
    have hc := (Complex.continuous_ofReal.tendsto _).comp (value_limit x y hx (H.range y hy) h)
    simpa only [Function.comp_def,Complex.ofReal_zero,zero_smul] using
      hc.smul (tendsto_const_nhds (x := H.P y))

theorem peak_limit (hx : 0 ≤ x ∧ x ≤ 1) :
    Tendsto (fun k : ℕ => (peak A x)^k) atTop (𝓝 (H.P x)) := by
  have h := tendsto_finset_sum H.points (fun y hy => peak_term H x y hx hy)
  have e : (∑ y ∈ H.points, if y = x then H.P y else 0) = H.P x := by
    by_cases he : x ∈ H.points
    · simp [he]
    · simp [he,H.outside x he]
  simpa only [e,← Finset.mul_sum,H.total,mul_one] using h

#print axioms XuGap.Measured.Sea.peak
#print axioms XuGap.Measured.Sea.shift_space
#print axioms XuGap.Measured.Sea.peak_space
#print axioms XuGap.Measured.Sea.peak_power
#print axioms XuGap.Measured.Sea.value_limit
#print axioms XuGap.Measured.Sea.peak_term
#print axioms XuGap.Measured.Sea.peak_limit

end XuGap.Measured.Sea
