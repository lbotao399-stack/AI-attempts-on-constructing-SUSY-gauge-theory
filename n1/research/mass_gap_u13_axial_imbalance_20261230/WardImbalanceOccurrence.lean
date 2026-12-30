import XuGap.WardImbalanceAbsorb
import XuGap.WardImbalanceDifference

/-!
# Unweighted probability of the nonzero-index event
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

def event := ∫ U, occupied (indexValue r U) ∂law r m

def fourth := ∫ U, (indexValue r U:ℝ)^4 ∂law r m

theorem int_square (j : ℤ) (h : j ≠ 0) : (1:ℝ) ≤ (j:ℝ)^2 := by
  have hx : 1 ≤ |j| := by
    have h₀ := abs_pos.mpr h
    omega
  have hh : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast hx
  simpa using pow_le_pow_left₀ zero_le_one hh 2

theorem int_event (j : ℤ) : occupied (j:ℝ) = min 1 ((j:ℝ)^2) := by
  by_cases h : j = 0
  · simp [occupied,h]
  rw [occupied,if_neg (by exact_mod_cast h),min_eq_left (int_square j h)]

theorem even_event (j : ℤ) (hj : Even j) : 4 * occupied (j:ℝ) ≤ (j:ℝ)^2 := by
  by_cases h : j = 0
  · simp [occupied,h]
  obtain ⟨k,hk⟩ := hj
  have hn : k ≠ 0 := by omega
  rw [occupied,if_neg (by exact_mod_cast h),hk,Int.cast_add]
  linarith only [int_square k hn]

variable (hm : 0 < m)
include hm

theorem occ_int :
    Integrable (fun U => occupied (indexValue r U)) (law r m) := by
  simp_rw [int_event]
  exact integrable_charge r m hm (f := fun x => min 1 (x^2)) (by fun_prop)

theorem fourth_int :
    Integrable (fun U => (indexValue r U:ℝ)^4) (law r m) :=
  integrable_charge r m hm (f := fun x : ℝ => x^4) (by fun_prop)

theorem event_le : 4 * event r m ≤ moment r m := by
  rw [event,← integral_const_mul,moment]
  refine integral_mono_ae ((occ_int r m hm).const_mul _) (sq_int r m hm) ?_
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  exact even_event _ (index_even r U hu)

#print axioms XuGap.WardImbalance.event
#print axioms XuGap.WardImbalance.fourth
#print axioms XuGap.WardImbalance.int_square
#print axioms XuGap.WardImbalance.int_event
#print axioms XuGap.WardImbalance.even_event
#print axioms XuGap.WardImbalance.occ_int
#print axioms XuGap.WardImbalance.fourth_int
#print axioms XuGap.WardImbalance.event_le

end XuGap.WardImbalance
