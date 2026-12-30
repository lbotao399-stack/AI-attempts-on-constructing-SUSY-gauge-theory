import XuGap.TransportPhysical

/-! Absolute exponential moment and all integer thresholds on the physical law. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory XuGap.WardImbalance XuGap.WardDefect
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea
variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)
variable {J : ℕ} {A B : ℂ} {D E : ℝ}

def charged (t : ℝ) :=
  ∫ U, Real.exp (t * |(indexValue r U:ℝ)| / 2) ∂law r m

theorem charged_int (hm : 0 < m) (t : ℝ) :
    Integrable (fun U => Real.exp (t * |(indexValue r U:ℝ)| / 2)) (law r m) :=
  integrable_charge r m hm (f := fun x : ℝ => Real.exp (t * |x| / 2)) (by fun_prop)

theorem charged_pair (hm : 0 < m) (t : ℝ) :
    charged r m t ≤ response r m t + response r m (-t) := by
  rw [response_eq r m hm, response_eq r m hm, ← integral_add (exp_int r m hm _)
    (exp_int r m hm _)]
  refine integral_mono (charged_int r m hm t)
    ((exp_int r m hm t).add (exp_int r m hm (-t))) ?_
  intro U
  let x := (indexValue r U:ℝ)
  change Real.exp (t * |x| / 2) ≤ Real.exp (t*x/2) + Real.exp (-t*x/2)
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h, mul_neg, ← neg_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem outer_integer {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (q : ℤ) :
    Real.exp (t * ((n:ℝ)+1) / 2) * (1 - (if q ∈ segment n then (1:ℝ) else 0)) ≤
      Real.exp (t * |(q:ℝ)| / 2) := by
  by_cases h : q ∈ segment n
  · rw [if_pos h, sub_self, mul_zero]
    exact (Real.exp_pos _).le
  have ha : (n:ℤ)+1 ≤ |q| := by
    simp only [segment, Finset.mem_Icc] at h
    rw [abs_eq_max_neg]
    omega
  have hb : (n:ℝ)+1 ≤ |(q:ℝ)| := by exact_mod_cast ha
  rw [if_neg h, sub_zero, mul_one, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb ht) (by norm_num)

theorem charged_tail (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.exp (t * ((n:ℝ)+1) / 2) * (1-window r m (segment n)) ≤ charged r m t := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  have hi := window_int r m hm (segment n)
  have he : (∫ _U, (1:ℝ) ∂law r m) = 1 := by simp
  have hc : (1-window r m (segment n)) =
      ∫ U, ((1:ℝ) - (if indexValue r U ∈ segment n then (1:ℝ) else 0)) ∂law r m := by
    rw [integral_sub (integrable_const _) hi, he, window]
  rw [hc, ← integral_const_mul]
  exact integral_mono (((integrable_const _).sub hi).const_mul _) (charged_int r m hm t)
    (fun _ => outer_integer ht n _)

#print axioms XuGap.LocalIndex.charged
#print axioms XuGap.LocalIndex.charged_int
#print axioms XuGap.LocalIndex.charged_pair
#print axioms XuGap.LocalIndex.outer_integer
#print axioms XuGap.LocalIndex.charged_tail

end XuGap.LocalIndex
end
