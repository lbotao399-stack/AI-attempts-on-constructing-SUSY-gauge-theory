import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace NonlinearImprovementAdmission
theorem face_price (p q d : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : d ≤ (p+q)/96) : d ≤ (p+q)/96 ∧ d ≤ (2/3 : ℝ)*(p+q) := by
  constructor
  · exact hd
  · linarith
theorem local_mean_price (x y d B : ℝ) (hx : x ≤ 2*B) (hy : y ≤ 2*B)
    (hd : d ≤ (x+y)/96) : d ≤ B/24 := by linarith
theorem signed_denominator (A B : ℝ) (_hB : 0≤B) (hA : A≥1-2*B)
    (hs : B≤1/4) : A≥1/2 := by linarith
theorem normalize_absolute (A B : ℝ) (hA : A≥1/2) (hB : 0≤B) : B/A≤2*B := by
  have ha : 0<A := by linarith
  apply (div_le_iff₀ ha).2
  nlinarith only [mul_le_mul_of_nonneg_right hA hB]
theorem reserve (c eta beta J C : ℝ) (hc : 0≤C)
    (hJ : J≤eta*beta^2) (he : C*eta≤c/2) :
    Real.exp (-c*beta^2+C*J) ≤ Real.exp (-c*beta^2/2) := by
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left hJ hc
  have h2 := mul_le_mul_of_nonneg_right he (sq_nonneg beta)
  nlinarith
theorem star_increments :
    (29130356480 : ℚ)/(4200^2*192)<9 ∧
    (38454511872 : ℚ)/(4200^2*192)<12 ∧
    (57619701632 : ℚ)/(4200^2*192)<18 := by norm_num
theorem curvature_shift (C H T tau : ℝ) (hH : 0≤H) (ht : tau≤T) :
    C+tau*H≤C+T*H := by linarith [mul_le_mul_of_nonneg_right ht hH]
theorem running_mass_margin : (12/25 : ℚ)<49/100 ∧ (49/100 : ℚ)<1/2 ∧
    (1/2 : ℚ)<3/5 ∧ (3/5 : ℚ)<77/100 := by norm_num
#print axioms face_price
#print axioms local_mean_price
#print axioms signed_denominator
#print axioms normalize_absolute
#print axioms reserve
#print axioms star_increments
#print axioms curvature_shift
#print axioms running_mass_margin
end NonlinearImprovementAdmission
