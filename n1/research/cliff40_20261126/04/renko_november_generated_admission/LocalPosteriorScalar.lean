import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace LocalPosteriorScalar

theorem riccati_residual (H : ℝ) (hH : 0 < H) :
    1-(H/(H+4))^2-3*(H/(H+4))/H-4/(H+4)^2 = 5*H/(H+4)^2 := by
  have h : H+4 ≠ 0 := by positivity
  field_simp [hH.ne',h]
  ring

theorem riccati_difference (H A : ℝ) (hH : 0 < H) :
    (1-A^2-3*A/H-4/(H+4)^2) +
        (A+H/(H+4)+3/H)*(A-H/(H+4)) = 5*H/(H+4)^2 := by
  calc
    _ = 1-(H/(H+4))^2-3*(H/(H+4))/H-4/(H+4)^2 := by ring
    _ = _ := riccati_residual H hH

theorem axis_dominates (M z : ℝ) (hM : 1/4 ≤ M)
    (hz1 : z ≤ 1) :
    z*M+(1-z)*(1-M)/3 ≤ M := by
  have h := mul_nonneg (sub_nonneg.mpr hz1) (show 0 ≤ 4*M-1 by linarith)
  nlinarith only [h]

theorem thermal_from_comparison (H A t : ℝ) (hH : 0 < H) (hHt : H ≤ 8*t)
    (hA : H/(H+4) ≤ A) :
    3/(1+2*t) ≤ 12*A/H := by
  have hT : 0 < 1+2*t := by linarith
  have hD : 0 < H+4 := by positivity
  calc
    _ ≤ 12/(H+4) := by
      apply (div_le_div_iff₀ hT hD).mpr
      linarith
    _ = 12*(H/(H+4))/H := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) hH.le

theorem thermal_threshold (t : ℝ) (ht : 0 ≤ t)
    (h : 3/(1+2*t) ≤ 1/432) : 1295/2 ≤ t := by
  have hpos : 0 < 1+2*t := by positivity
  have hh := (div_le_iff₀ hpos).mp h
  linarith only [hh]

theorem minkowski_barrier (c L E tau : ℝ) (ht : 0 ≤ tau)
    (h : c ≤ 4*tau+2*L*Real.sqrt (2*E)) :
    (max 0 (c-2*L*Real.sqrt (2*E)))^2/16 ≤ tau^2 := by
  have hh : max 0 (c-2*L*Real.sqrt (2*E)) ≤ 4*tau := by
    apply max_le <;> linarith
  have h0 : 0 ≤ max 0 (c-2*L*Real.sqrt (2*E)) := le_max_left _ _
  have hh2 := mul_self_le_mul_self h0 hh
  nlinarith only [hh2]

theorem explicit_entropy_budget (beta A B E : ℝ)
    (hb : 0 < beta) (hA : 4608*A ≤ beta)
    (hB : 4608*B ≤ Real.sqrt beta)
    (h : E ≤ 1/2304+A/beta+B/Real.sqrt beta) :
    E ≤ 1/1152 := by
  have hroot := Real.sqrt_pos.mpr hb
  have ha : A/beta ≤ 1/4608 := (div_le_iff₀ hb).mpr (by linarith)
  have hb' : B/Real.sqrt beta ≤ 1/4608 := (div_le_iff₀ hroot).mpr (by linarith)
  linarith only [h,ha,hb']

theorem squared_beta_budget (beta B : ℝ) (hb : 0 ≤ beta)
    (hB : (4608*B)^2 ≤ beta) :
    4608*B ≤ Real.sqrt beta := by
  by_contra! h
  have hr := Real.sqrt_nonneg beta
  have hh := mul_self_lt_mul_self hr h
  rw [Real.mul_self_sqrt hb] at hh
  nlinarith only [hh,hB]

theorem explicit_defect_barrier (E tau : ℝ) (hE : 0 ≤ E)
    (hm : E ≤ 1/1152)
    (h : 2 ≤ 4*tau+6*Real.sqrt (2*E)) :
    49/256 ≤ tau^2 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 2*E by positivity)
  have hs : Real.sqrt (2*E) ≤ 1/24 := by
    by_contra! hbad
    have hh := mul_self_lt_mul_self (show (0:ℝ) ≤ 1/24 by norm_num) hbad
    nlinarith only [hh,hsq,hm]
  have ht : 7/16 ≤ tau := by linarith only [h,hs]
  have hh := mul_self_le_mul_self (show (0:ℝ) ≤ 7/16 by norm_num) ht
  nlinarith only [hh]

theorem violates_good (tau : ℝ) (h : 49/256 ≤ tau^2) :
    ¬ tau^2 ≤ 1/432 := by linarith

#print axioms riccati_residual
#print axioms riccati_difference
#print axioms axis_dominates
#print axioms thermal_from_comparison
#print axioms thermal_threshold
#print axioms minkowski_barrier
#print axioms explicit_entropy_budget
#print axioms squared_beta_budget
#print axioms explicit_defect_barrier
#print axioms violates_good
end LocalPosteriorScalar
