import XuGap.WardImbalanceTail

/-!
# A second moment forces positive probability on a bounded list
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def central (L : ℕ) := Finset.Icc (-(L:ℤ)) (L:ℤ)

theorem inside (L : ℕ) (j : ℤ) :
    (L:ℝ)^2 ≤ (L:ℝ)^2 * (if j ∈ central L then (1:ℝ) else 0) + (j:ℝ)^2 := by
  by_cases h : j ∈ central L
  · rw [if_pos h,mul_one]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [if_neg h,mul_zero,zero_add]
  simp only [central,Finset.mem_Icc] at h
  have hs : (L:ℤ) ≤ |j| := by
    rw [abs_eq_max_neg]
    omega
  have ht : (L:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast hs
  simpa only [sq_abs] using pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2

variable (hm : 0 < m)
include hm

theorem window_int (S : Finset ℤ) :
    Integrable (fun U => if indexValue r U ∈ S then (1:ℝ) else 0) (law r m) := by
  have hi := integrable_finset_sum S (fun a _ => spot_int r m hm a)
  simpa only [spot_equal,Finset.sum_ite_eq] using hi

theorem tight (L : ℕ) :
    (L:ℝ)^2 * (1 - window r m (central L)) ≤ moment r m := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  let g (U : r.gaugeConfig) := if indexValue r U ∈ central L then (1:ℝ) else 0
  have hg : Integrable g (law r m) := window_int r m hm _
  have h : (∫ _U, (L:ℝ)^2 ∂law r m) ≤
      ∫ U, (L:ℝ)^2*g U + (indexValue r U:ℝ)^2 ∂law r m :=
    integral_mono (integrable_const _) ((hg.const_mul _).add (sq_int r m hm))
      (fun U => inside L (indexValue r U))
  rw [integral_const,show (law r m).real Set.univ = 1 by simp,one_smul,
    integral_add (hg.const_mul _) (sq_int r m hm),integral_const_mul] at h
  change (L:ℝ)^2 ≤ (L:ℝ)^2 * window r m (central L) + moment r m at h
  linarith only [h]

#print axioms XuGap.WardImbalance.central
#print axioms XuGap.WardImbalance.inside
#print axioms XuGap.WardImbalance.window_int
#print axioms XuGap.WardImbalance.tight

end XuGap.WardImbalance
