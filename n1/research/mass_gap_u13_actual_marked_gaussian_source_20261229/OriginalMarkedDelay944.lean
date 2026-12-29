import Mathlib.Data.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Quantitative original marked delay (Integration §2 Eq2).
u = log log y, S_y = exp (u²), g = exp (-exp (u)/2).
The same original b(x) lies between exp (2u)/4 and exp (2u)+1
once log x≥ (log y)/2 and x≤y. No new fitted seed radius. -/
namespace XuGap
open Real
set_option maxHeartbeats 1000000

theorem originalMarkedDelay1_944 {u b j:ℝ}
    (hu:2≤u) (hj:0≤j) (hb:0≤b) (hbu:b≤exp (2*u)+1) (huj:4*j≤u) :
    (1+b)^j/exp (u^2) ≤ 3^j * exp (-(u^2)/2) := by
  have he:1≤exp (2*u):=Real.one_le_exp (by linarith)
  have h1:1+b≤3*exp (2*u):=by linarith
  have hs:0<exp (u^2):=Real.exp_pos _
  apply (div_le_iff₀ hs).2
  have hpow:=Real.rpow_le_rpow (by linarith : 0≤1+b) h1 hj
  refine hpow.trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (Real.exp_nonneg _),←Real.exp_mul]
  rw [show 3^j*exp (-(u^2)/2)*exp (u^2)=3^j*exp (-(u^2)/2+u^2) by rw [mul_assoc,←Real.exp_add]]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3) _)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right huj (show 0≤u by linarith)]

theorem originalMarkedDelay2_944 {u b j α:ℝ}
    (hu:2≤u) (hj:0≤j) (hα:0<α) (hb:0≤b)
    (hbu:b≤exp (2*u)+1) (huα:24*j/α≤u) :
    exp (-exp u/2)^α*(1+b+exp (u^2))^j ≤ 4^j*exp (-α*exp u/4) := by
  have h0:0≤u:=by linarith
  have h1:exp (2*u)≤exp (u^2):=Real.exp_le_exp.mpr (by nlinarith)
  have hS:1≤exp (u^2):=Real.one_le_exp (by positivity)
  have hb':1+b+exp (u^2)≤4*exp (u^2):=by linarith
  have hpow:=Real.rpow_le_rpow (by positivity : 0≤1+b+exp (u^2)) hb' hj
  refine (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (exp_nonneg _) _)).trans ?_
  rw [←Real.exp_mul,Real.mul_rpow (by norm_num : (0:ℝ)≤4) (Real.exp_nonneg _),←Real.exp_mul]
  rw [←mul_assoc,mul_comm (exp (-exp u/2*α)) (4^j),mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num : (0:ℝ)≤4) _)
  apply Real.exp_le_exp.mpr
  have hexp:=Real.pow_div_factorial_le_exp u h0 3
  norm_num at hexp
  have hαu:24*j≤α*u:=by
    have hh:24*j≤u*α:=(div_le_iff₀ hα).1 huα
    linarith
  have q:=mul_le_mul_of_nonneg_right hαu (sq_nonneg u)
  have q2:=mul_le_mul_of_nonneg_left hexp hα.le
  nlinarith

theorem originalMarkedDelay3_944 {u b j c:ℝ}
    (hc:0<c)
    (hbl:exp (2*u)/4≤b) (hS:exp (2*u)≤exp (2*u^2))
    (hce:4*j≤c*exp u) :
    exp (exp u/2*j) * (exp (-c*b)+exp (-c*exp (2*u^2))) ≤
      2*exp (-c*exp (2*u)/8) := by
  have hsq:exp (2*u)=exp u*exp u:=by rw [show 2*u=u+u by ring,Real.exp_add]
  have hup:=mul_le_mul_of_nonneg_right hce (exp_nonneg u)
  have hb':c*(exp (2*u)/4)≤c*b:=mul_le_mul_of_nonneg_left hbl hc.le
  have hS':c*exp (2*u)≤c*exp (2*u^2):=mul_le_mul_of_nonneg_left hS hc.le
  rw [mul_add,←Real.exp_add,←Real.exp_add]
  rw [hsq] at hb' hS' ⊢
  have ha:exp u/2*j + -c*b≤-c*(exp u*exp u)/8:=by nlinarith
  have hd:exp u/2*j + -c*exp (2*u^2)≤-c*(exp u*exp u)/8:=by
    nlinarith [mul_nonneg hc.le (mul_nonneg (exp_nonneg u) (exp_nonneg u))]
  nlinarith [Real.exp_le_exp.mpr ha,Real.exp_le_exp.mpr hd]

#print axioms originalMarkedDelay1_944
#print axioms originalMarkedDelay2_944
#print axioms originalMarkedDelay3_944
end XuGap
