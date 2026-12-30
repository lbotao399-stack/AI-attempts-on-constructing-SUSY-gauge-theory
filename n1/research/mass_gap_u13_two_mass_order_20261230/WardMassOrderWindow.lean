import XuGap.WardMassOrderUpper
import XuGap.WardImbalanceTight

/-!
# A trace comparison forces a bounded window of integer sectors
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
open XuGap.WardImbalance
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem damped_at (h : ℝ) (L : ℕ) (j : ℤ) :
    attenuation h j ≤
      (if j ∈ central L then (1:ℝ) else 0) + attenuation h L := by
  by_cases hj : j ∈ central L
  · rw [if_pos hj]
    refine le_add_of_le_of_nonneg ?_ (Real.exp_pos _).le
    rw [attenuation,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  rw [if_neg hj,zero_add]
  have hd : (L:ℤ) ≤ |j| := by
    simp only [central,Finset.mem_Icc] at hj
    rw [abs_eq_max_neg]
    omega
  have he : (L:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast hd
  rw [attenuation,attenuation,Real.exp_le_exp,neg_le_neg_iff,abs_of_nonneg (Nat.cast_nonneg _)]
  gcongr

theorem damped_le (hv : 0 < v) (h : ℝ) (L : ℕ) :
    damped r v h ≤ window r (Real.sqrt v) (central L) + attenuation h L := by
  have hm := Real.sqrt_pos.mpr hv
  letI : IsProbabilityMeasure (law r (Real.sqrt v)) := normalized _ _ r.geometry.even hm
  have hi := window_int r _ hm (central L)
  have hk : Integrable (fun _ => attenuation h L) (law r (Real.sqrt v)) := integrable_const _
  have ht := integral_mono (integrable_charge r _ hm (attenuation_cont h)) (hi.add hk)
    (fun U => damped_at h L (indexValue r U))
  rw [integral_add' hi hk, integral_const, show (law r (Real.sqrt v)).real Set.univ = 1 by simp,
    one_smul] at ht
  exact ht

theorem force_window (hv : 0 < v) (L : ℕ) {p : ℝ}
    (hp : p + attenuation h L < damped r v h) :
    p < window r (Real.sqrt v) (central L) := by
  linarith only [hp,damped_le r hv h L]

#print axioms XuGap.WardMassOrder.damped_at
#print axioms XuGap.WardMassOrder.damped_le
#print axioms XuGap.WardMassOrder.force_window

end XuGap.WardMassOrder
