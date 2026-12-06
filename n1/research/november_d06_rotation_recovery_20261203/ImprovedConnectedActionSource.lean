import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
namespace ImprovedConnectedActionSource
theorem shift_variance (m s b : ℝ) : (s-2*b*m+b^2)-(m-b)^2=s-m^2 := by ring
theorem centered_tower (whole loc rest z h : ℝ) (hf : whole=loc+rest) :
    whole*(z-h)=loc*(z-h)+rest*(z-h) := by rw [hf]; ring
theorem gaussian_quadratic_scalar (u f : ℝ) :
    (1/2 : ℝ)*(5/2*f)*(6*u^2)=15/2*f*u^2 := by ring
theorem covariance_lower (c C J V W B : ℝ) (hc : 0≤c) (hC : 0<C)
    (hJ : 0<J) (hV : 0≤V) (hB : c*J≤B) (hW : W≤C*J)
    (hcs : B^2≤V*W) : c^2*J/C≤V := by
  have h0 : 0≤c*J := mul_nonneg hc hJ.le
  have h1 : (c*J)^2≤B^2 := by nlinarith only [h0,hB,mul_nonneg (sub_nonneg.mpr hB) (show 0≤B+c*J by linarith)]
  have hh : V*W≤V*(C*J) := mul_le_mul_of_nonneg_left hW hV
  have h2 : (c^2*J)*J≤(V*C)*J := by calc
    (c^2*J)*J = (c*J)^2 := by ring
    _ ≤ B^2 := h1
    _ ≤ V*W := hcs
    _ ≤ V*(C*J) := hh
    _ = (V*C)*J := by ring
  have h3 := (le_of_mul_le_mul_right h2 hJ)
  exact (div_le_iff₀ hC).2 h3
theorem active_average (J E q : ℝ) (hJ : 0≤J) (hq : q≤1/2)
    (he : E≥J*(1-q)) : E≥J/2 := by
  have h := mul_le_mul_of_nonneg_left hq hJ
  nlinarith
theorem normalized_response (sumf V W c : ℝ) (hc : c=W/V) :
    sumf*c=(sumf/V)*W := by rw [hc]; ring
theorem moment_restore_lower (a b target err : ℝ)
    (ha : a≥2*target) (hab : b≥a-err) (he : err≤target) : b≥target := by linarith
theorem moment_variance_difference (x y m n R S : ℝ)
    (hxy : x-y≤R) (hmn : (m-n)*(m+n)≥ -S) :
    (x-m^2)-(y-n^2)≤R+S := by nlinarith
#print axioms shift_variance
#print axioms centered_tower
#print axioms gaussian_quadratic_scalar
#print axioms covariance_lower
#print axioms active_average
#print axioms normalized_response
#print axioms moment_restore_lower
#print axioms moment_variance_difference
end ImprovedConnectedActionSource
