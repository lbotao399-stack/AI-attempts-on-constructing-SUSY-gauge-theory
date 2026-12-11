import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace D06Star150
theorem groupEnergy (a b c : ℝ) :
  (a+b)/64-c/16 = (3*(a+b-2*c)-(a+b+2*c))/128 := by ring

theorem temporalRow : (-3/8:ℚ)+4*(-1/8) = -7/8 := by norm_num
theorem spatialRows : (-3/8:ℚ)-(3/8+2*(1/8)) = -1 := by norm_num

theorem signedPairs (a b c d e f : ℝ) (h:a+b+c+d+e+f=0) :
  c*d+c*e+c*f+d*e+d*f+e*f-a*b =
    (a^2+b^2-c^2-d^2-e^2-f^2)/2 := by
  have h₁ : c+d+e+f = -(a+b) := by linarith
  have h₂ := congrArg (fun x : ℝ => x^2) h₁
  nlinarith [h₂]

theorem starScore (a b c d e f : ℝ) (h:a+b+c+d+e+f=0) :
 ((-3/8:ℝ)*(a+b)+(5/8)*(c+d+e+f))=-(a+b) := by linarith

theorem temporalScore (a b c d e f : ℝ) (h:a+b+c+d+e+f=0) :
  (-7/8:ℝ)*(a+b+c+d+e+f)=0 := by rw [h]; ring
theorem parallelGradient (t a alpha s : ℝ) :
  (t*a-alpha*s)-a=(t-1)*a-alpha*s := by ring

theorem combinedForce : (1:ℚ)/(4*6)-1/32=1/96 := by norm_num

#print axioms combinedForce
#print axioms groupEnergy
#print axioms temporalRow
#print axioms spatialRows
#print axioms signedPairs
#print axioms starScore
#print axioms temporalScore
#print axioms parallelGradient
end D06Star150
