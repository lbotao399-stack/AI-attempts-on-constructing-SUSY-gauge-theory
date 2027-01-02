import FlatEdge
import Mathlib.Analysis.SpecificLimits.Normed

/-! # From temporal Fourier bounds to a uniform bound in the angle

The input groups the positive and negative harmonics ±(j+1)N for
one spatial mode, including the two charged colors. The analytic
derivation of that input is in FlatCircle.md.
-/
namespace Paper.Reflection
open Filter
open scoped Topology
variable {N : ℕ} {ι : Type*}

theorem flat_alias_bound (hn : 1 ≤ N) (s : Finset ι) (hs : s.card ≤ N^3)
    (f : ι → ℕ → ℂ) (u : ι → ℂ)
    (hf : ∀ p ∈ s, HasSum (f p) (u p))
    (hb : ∀ p ∈ s, ∀ j, ‖f p j‖ ≤ 1024 * (2/3:ℝ)^((j+1)*N)) :
    ‖∑ p ∈ s, u p‖ ≤ 3072 * (N:ℝ)^3 * (2/3:ℝ)^N := by
  let r : ℝ := (2/3:ℝ)^N
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r ≤ 2/3 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) hn).trans_eq (pow_one _)
  have hh := (hasSum_geometric_of_lt_one hr (show r < 1 by linarith)).mul_left (1024*r)
  have hg : (1-r)⁻¹ ≤ 3 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-r)]
    linarith
  have hp (p : ι) (h : p ∈ s) : ‖u p‖ ≤ 3072*r := by
    refine ((hf p h).norm_le_of_bounded hh ?_).trans ?_
    · intro j
      exact (hb p h j).trans_eq (by rw [mul_comm (j+1) N,pow_mul,pow_succ]; unfold r; ring)
    · linarith only [mul_le_mul_of_nonneg_left hg hr]
  calc
    _ ≤ ∑ _p ∈ s, 3072*r := norm_sum_le_of_le _ hp
    _ = (s.card:ℝ) * (3072*r) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (N:ℝ)^3 * (3072*r) := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)
    _ = _ := by unfold r; ring

theorem flat_alias_error {G L : ℂ} {b : ℝ} (hg : ‖G‖ ≤ 1) (hL : ‖L‖ ≤ b)
    (hb : b ≤ 1) : ‖G * Complex.exp L - G‖ ≤ 2 * b := by
  rw [← mul_sub_one,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hg).trans
    ((Complex.norm_exp_sub_one_le (hL.trans hb)).trans (by linarith only [hL]))

theorem flat_alias_limit (d : ℕ) :
    Tendsto (fun N : ℕ => (N:ℝ)^d * (6144 * (N:ℝ)^3 * (2/3:ℝ)^N)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one (d+3)
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).const_mul 6144
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  rw [pow_add]
  ring

end Paper.Reflection
