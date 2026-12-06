import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace ImprovedConditionalHeat
theorem occurrence_counts : (240+48+48 : ℕ)=336 ∧ (240+2*48+3*48 : ℕ)=480 ∧ (240+4*48+9*48 : ℕ)=864 ∧ (240+4*48+48 : ℕ)=480 := by norm_num
theorem compact_perturbation_prices : (336 : ℚ)/96=7/2 ∧ (480 : ℚ)/192=5/2 ∧ (864 : ℚ)/192=9/2 := by norm_num
theorem min_ball_margin : (3 : ℚ)*(1/8-1/384)>7/25 := by norm_num
theorem strict_hessian (a t h : ℝ) (ha : a≥3) (ht : t≤2/25) (hh : h≥a*(7/8)-t*(9/2)) : h>2 := by linarith
theorem exterior_gap_margin : (3 : ℚ)*(1/8-1/384)-7/25>2/25 := by norm_num
theorem critical_offset (d : ℝ) (hd : 3*(23/24)*d≤1/5) : d<7/100 := by linarith
theorem replica_price (a b c : ℝ) (h : c≤2*a+2*b) (hab : a=b) : c/1536≤a/384 := by linarith
theorem pressure_single_cost : (1 : ℚ)/(256*(31/5))>1/4096 := by norm_num
theorem restored_pressure (V E eps beta num : ℝ) (hE : E≥V/4096) (he : 4*beta*V*eps≤V/8192) (hn : num≥E-4*beta*V*eps) : num≥V/8192 := by linarith
theorem restored_division (num den V : ℝ) (hd : 0<den) (hd' : den≤1) (hV : 0≤V) (hn : num≥V/8192) : num/den≥V/8192 := by
  apply (le_div_iff₀ hd).2
  have h : 0≤V/8192 := by linarith
  have hh := mul_le_mul_of_nonneg_left hd' h
  linarith
#print axioms occurrence_counts
#print axioms compact_perturbation_prices
#print axioms min_ball_margin
#print axioms strict_hessian
#print axioms exterior_gap_margin
#print axioms critical_offset
#print axioms replica_price
#print axioms pressure_single_cost
#print axioms restored_pressure
#print axioms restored_division
end ImprovedConditionalHeat
