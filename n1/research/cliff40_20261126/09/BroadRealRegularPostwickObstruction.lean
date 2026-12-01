import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace BroadRealRegularPostwickObstruction

theorem accretive_inverse_scalar (gamma M a y v : ℝ)
    (hg : 0 < gamma) (hM : 0 < M) (_hy : 0 ≤ y) (hv : 0 ≤ v)
    (h₁ : gamma*y^2 ≤ a) (h₂ : v ≤ M*y) :
    gamma*v^2/M^2 ≤ a := by
  have hh : v^2 ≤ (M*y)^2 := pow_le_pow_left₀ hv h₂ 2
  apply (div_le_iff₀ (show 0 < M^2 by positivity)).2
  calc
    gamma*v^2 ≤ gamma*(M*y)^2 := mul_le_mul_of_nonneg_left hh hg.le
    _ = gamma*y^2*M^2 := by ring
    _ ≤ a*M^2 := mul_le_mul_of_nonneg_right h₁ (by positivity)

theorem monomer_lower (s d : ℂ) (c₁ c₂ t : ℝ)
    (_h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (ht : 0 ≤ t)
    (hs : c₁ ≤ ‖s‖) (hd : c₂ ≤ ‖d‖) :
    6*t*c₁*c₂ ≤ ‖(6*t:ℂ)*Complex.I*s*d‖ := by
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  gcongr

theorem saturation_size (n k : ℕ) (h : 2*n ≤ 2*k) : n ≤ k := by omega

theorem child_slot_bound (u : ℝ) (n : ℕ) (hu : 0 ≤ u) (h : u ≤ 1) :
    (1+u)^n ≤ (2:ℝ)^n := by
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

theorem root_one_step {ι : Type*} (S : Finset ι) (a : ι → ℝ) (k : ι → ℕ)
    (u : ℝ) (hu : 0 ≤ u) (h : u ≤ 1) (ha : ∀ x∈ S, 0 ≤ a x)
    (H : ℝ) (hH : ∑ x∈S, a x*2^(k x) ≤ H) :
    ∑ x∈S, a x*(1+u)^(k x) ≤ H := by
  apply le_trans _ hH
  exact Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (child_slot_bound u (k x) hu h) (ha x hx)

theorem ratio_error_nonzero (z : ℂ) (h : ‖z-1‖ ≤ 1/2) : 1/2 ≤ ‖z‖ := by
  have hh := norm_add_le (1-z) z
  rw [sub_add_cancel, norm_one, norm_sub_rev] at hh
  linarith

theorem phase_split (a b c : ℂ) :
    ‖a+b‖ - ‖c‖ ≤ ‖a‖+‖b‖ := by
  have h := norm_add_le a b
  linarith [norm_nonneg c]

#print axioms accretive_inverse_scalar
#print axioms monomer_lower
#print axioms saturation_size
#print axioms child_slot_bound
#print axioms root_one_step
#print axioms ratio_error_nonzero
#print axioms phase_split

end BroadRealRegularPostwickObstruction
