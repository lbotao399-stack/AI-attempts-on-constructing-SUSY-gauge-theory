import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Supporting finite algebra for the Wilson local complete additive mass
source gap measure. This is not formalization of the analytic estimates. -/
namespace D06FullMassGap

theorem massDenominator (b c S : ℚ)
    (h : 2*b*c = 1+b^2+S) :
    c^2-1-(b-c)^2 = S := by nlinarith only [h]

theorem scalarPairPositive (d e c f : ℚ) (_hd : 0 ≤ d) (he : 0 ≤ e)
    (hc : -d ≤ c ∧ c ≤ d) (hf : -e ≤ f ∧ f ≤ e) :
    0 ≤ d*e-c*f := by
  rcases le_total 0 c with hcp | hcn
  · have h1 := mul_le_mul_of_nonneg_left hf.2 hcp
    have h2 := mul_le_mul_of_nonneg_right hc.2 he
    linarith only [h1,h2]
  · have h1 : c*f ≤ (-c)*e := by
      have hh := mul_le_mul_of_nonpos_left hf.1 hcn
      nlinarith only [hh]
    have h2 := mul_le_mul_of_nonneg_right (show -c ≤ d by linarith only [hc.1]) he
    linarith only [h1,h2]

theorem massThreshold :
    6*(1/2:ℚ)^2*(1/2)^2*(1/180)=1/480 := by norm_num

theorem tiltedSix :
    (3/2:ℚ) / 720 = 1/480 := by norm_num

theorem coincidentCorrection (C D : ℚ) :
    -6*(C+D)^2+12*D*(C+D)=6*(D^2-C^2) := by ring

#print axioms massDenominator
#print axioms scalarPairPositive
#print axioms massThreshold
#print axioms tiltedSix
#print axioms coincidentCorrection
end D06FullMassGap
