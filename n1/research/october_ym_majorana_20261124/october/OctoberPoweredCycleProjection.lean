-- SPDX-License-Identifier: Apache-2.0
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The discrete class-angle projection for an observed power of a temporal Wilson loop.
The dimension is written as d+1, so the two Haar-weighted frequencies are d and d+2. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open Finset

theorem powered_cycle_mode {h : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ h) (a : ℂ) (m : ℕ) :
    (∑ i ∈ range h, (a * ζ ^ i) ^ m) = if h ∣ m then (h : ℂ) * a ^ m else 0 := by
  have swap (i : ℕ) : (a * ζ ^ i) ^ m = a ^ m * (ζ ^ m) ^ i := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm i m, pow_mul]
  simp_rw [swap]
  rw [← mul_sum]
  by_cases hm : h ∣ m
  · simp [hm, (hz.pow_eq_one_iff_dvd m).mpr hm, mul_comm]
  · have ht : (ζ ^ m) ^ h = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have hn : ζ ^ m - 1 ≠ 0 := sub_ne_zero.mpr (fun he => hm ((hz.pow_eq_one_iff_dvd m).mp he))
    have hs := geom_sum_mul (ζ ^ m) h
    rw [ht, sub_self] at hs
    simp [hm, (mul_eq_zero.mp hs).resolve_right hn]

/-- Taking real parts at unit circle inputs gives the disintegration coefficient.
This includes inputs lying above the endpoint angles zero and pi. -/
theorem powered_cycle_projection {h : ℕ} {ζ : ℂ} (hh : h ≠ 0)
    (hz : IsPrimitiveRoot ζ h) (a : ℂ) (d : ℕ) :
    (∑ i ∈ range h, ((a * ζ ^ i) ^ d - (a * ζ ^ i) ^ (d + 2))) / (h : ℂ) =
      (if h ∣ d then a ^ d else 0) - (if h ∣ d + 2 then a ^ (d + 2) else 0) := by
  rw [sum_sub_distrib, powered_cycle_mode hz, powered_cycle_mode hz]
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  split_ifs <;> field_simp <;> ring

theorem powered_cycle_haar_weight (x : ℝ) (d : ℕ) :
    2 * Real.sin x * Real.sin (((d : ℝ) + 1) * x) =
      Real.cos (d * x) - Real.cos (((d : ℝ) + 2) * x) := by
  rw [Real.cos_sub_cos,
    show ((d : ℝ) * x + (d + 2) * x) / 2 = (d + 1) * x by ring,
    show ((d : ℝ) * x - (d + 2) * x) / 2 = -x by ring, Real.sin_neg]
  ring

#print axioms powered_cycle_mode
#print axioms powered_cycle_projection
#print axioms powered_cycle_haar_weight
end OctoberRecovery
