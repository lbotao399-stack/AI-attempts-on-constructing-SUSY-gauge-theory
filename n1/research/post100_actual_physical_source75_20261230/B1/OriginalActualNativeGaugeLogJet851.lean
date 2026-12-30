import OriginalActualNativeOrderedPathAnalyticJet851
import Mathlib.Analysis.Calculus.Deriv.Add

set_option maxRecDepth 8000
set_option maxHeartbeats 600000
namespace XuGap.ActualNativeGaugeLogJet851
open ActualFiniteSU2OverlapU01
open scoped Matrix BigOperators
noncomputable section
local instance : NormedRing Mat2 := Matrix.linftyOpNormedRing
local instance : NormedAlgebra ℝ Mat2 := Matrix.linftyOpNormedAlgebra

def expAlong (X : Mat2) (t : ℝ) : Mat2 := NormedSpace.exp ℝ (t • X)
def expAlongD (X : Mat2) (t : ℝ) : Mat2 := X*expAlong X t

theorem expAlong_zero (X : Mat2) : expAlong X 0=1 := by simp [expAlong,NormedSpace.exp_zero]
theorem expAlongD_zero (X : Mat2) : expAlongD X 0=X := by simp [expAlongD,expAlong_zero]

theorem expAlong_hasDerivAt (X : Mat2) (t : ℝ) :
    HasDerivAt (expAlong X) (expAlongD X t) t := by
  simpa only [expAlong,expAlongD] using (hasDerivAt_exp_smul_const' (𝕂:=ℝ) X t)

theorem expAlongD_hasDerivAt (X : Mat2) (t : ℝ) :
    HasDerivAt (expAlongD X) (X*expAlongD X t) t := by
  exact (expAlong_hasDerivAt X t).const_mul X

/-- The actual three exponentials of the native gauge-transformed link
in a fixed real left exponential chart. -/
def gaugeWord (A B C : Mat2) (t : ℝ) : Mat2 := expAlong A t * expAlong B t * expAlong C t

def gaugeWordD (A B C : Mat2) (t : ℝ) : Mat2 :=
  (expAlongD A t * expAlong B t + expAlong A t * expAlongD B t)*expAlong C t
    + (expAlong A t * expAlong B t)*expAlongD C t

theorem gaugeWord_hasDerivAt (A B C : Mat2) (t : ℝ) :
    HasDerivAt (gaugeWord A B C) (gaugeWordD A B C t) t := by
  exact ((expAlong_hasDerivAt A t).mul (expAlong_hasDerivAt B t)).mul (expAlong_hasDerivAt C t)

theorem gaugeWordD_zero (A B C : Mat2) : gaugeWordD A B C 0 = A+B+C := by
  simp [gaugeWordD,expAlong_zero,expAlongD_zero]

theorem gaugeWord_deriv (A B C : Mat2) (t : ℝ) :
    deriv (gaugeWord A B C) t=gaugeWordD A B C t :=
  (gaugeWord_hasDerivAt A B C t).deriv

/-- True real second derivative of the actual gauge word at the
identity; not a formal assumption about a Lie bracket expansion. -/
theorem gaugeWord_second (A B C : Mat2) :
    HasDerivAt (fun t:ℝ=>deriv (gaugeWord A B C) t)
      (A*A+B*B+C*C+(A*B+A*B)+(A*C+A*C)+(B*C+B*C)) 0 := by
  simp_rw [gaugeWord_deriv]
  have hA := expAlong_hasDerivAt A 0
  have hB := expAlong_hasDerivAt B 0
  have hC := expAlong_hasDerivAt C 0
  have hdA := expAlongD_hasDerivAt A 0
  have hdB := expAlongD_hasDerivAt B 0
  have hdC := expAlongD_hasDerivAt C 0
  have hAB := HasDerivAt.add (hdA.mul hB) (hA.mul hdB)
  have h := HasDerivAt.add (hAB.mul hC) ((hA.mul hB).mul hdC)
  change HasDerivAt (fun t:ℝ=>
    (expAlongD A t * expAlong B t + expAlong A t * expAlongD B t)*expAlong C t
      + (expAlong A t * expAlong B t)*expAlongD C t) _ 0
  convert h using 1
  · simp only [expAlong_zero,expAlongD_zero,mul_one,one_mul]
    noncomm_ring

/-- The second derivative of the left-log chart equals the true gauge
word's second derivative minus the square of its first coefficient.
This algebraically identifies the actual doubled logarithmic correction;
the usual local logarithm expansion at 1 supplies this expression. -/
def logQuadraticTwice (A B C : Mat2) : Mat2 :=
  (A*A+B*B+C*C+(A*B+A*B)+(A*C+A*C)+(B*C+B*C))-(A+B+C)*(A+B+C)

def commutator (A B : Mat2) : Mat2 := A*B-B*A

theorem logQuadraticTwice_eq (A B C : Mat2) :
    logQuadraticTwice A B C =
      commutator A B+commutator A C+commutator B C := by
  unfold logQuadraticTwice commutator
  noncomm_ring

variable {n:ℕ} [NeZero n]
def actualGaugeLinkCurve (a : Link n→Mat2) (phi : Site n→Mat2)
    (e : Link n) (t:ℝ) : Mat2 :=
  gaugeWord (-phi e.1) (a e) (phi (advance e.1 e.2)) t

/-- Native gradient first coefficient in the original actual gauge
convention g_x=exp(-t phi_x), g_y inverse on the right. -/
theorem actualGaugeLink_first (a : Link n→Mat2) (phi : Site n→Mat2) (e:Link n) :
    HasDerivAt (actualGaugeLinkCurve a phi e)
      (a e+phi (advance e.1 e.2)-phi e.1) 0 := by
  have h := gaugeWord_hasDerivAt (-phi e.1) (a e) (phi (advance e.1 e.2)) 0
  rw [gaugeWordD_zero] at h
  convert h using 1
  · abel

theorem actualGaugeLink_logQuadratic (a:Link n→Mat2) (phi:Site n→Mat2) (e:Link n) :
    logQuadraticTwice (-phi e.1) (a e) (phi (advance e.1 e.2)) =
      -(commutator (phi e.1) (a e)) -
      commutator (phi e.1) (phi (advance e.1 e.2)) +
      commutator (a e) (phi (advance e.1 e.2)) := by
  rw [logQuadraticTwice_eq]
  unfold commutator
  noncomm_ring

end
end XuGap.ActualNativeGaugeLogJet851
#print axioms XuGap.ActualNativeGaugeLogJet851.expAlong_hasDerivAt
#print axioms XuGap.ActualNativeGaugeLogJet851.expAlongD_hasDerivAt
#print axioms XuGap.ActualNativeGaugeLogJet851.gaugeWord_hasDerivAt
#print axioms XuGap.ActualNativeGaugeLogJet851.gaugeWord_second
#print axioms XuGap.ActualNativeGaugeLogJet851.logQuadraticTwice_eq
#print axioms XuGap.ActualNativeGaugeLogJet851.actualGaugeLink_first
#print axioms XuGap.ActualNativeGaugeLogJet851.actualGaugeLink_logQuadratic
