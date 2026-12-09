import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Finite algebra used in D06 R95. These lemmas do not mechanize the
actual Wilson measure, conditional Ward identity, Gaussian approximation,
or any physical continuum limit. -/
namespace D06R95Heat

def geom {R : Type*} [Ring R] (k : R) : ℕ → R
  | 0 => 0
  | n+1 => geom k n + k^n

/-- Telescoping works without assuming a commutative operator algebra. -/
theorem heatTelescope {R : Type*} [Ring R] (k : R) (n : ℕ) :
    geom k n*(1-k) + k^n = 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [geom,pow_succ]
    calc
      (geom k n + k^n)*(1-k) + k^n*k = geom k n*(1-k) + k^n := by noncomm_ring
      _ = 1 := ih

/-- Apply the (right) telescoping identity with a Hodge split.
Switching to a left split uses the known commutation of the cubical shifts. -/
theorem heatHodgeSplit {R : Type*} [Ring R] (a b k u : R)
    (hs : a+b=1-k) (n : ℕ) :
    geom k n*a*u + geom k n*b*u + k^n*u = u := by
  calc
    _ = (geom k n*(a+b)+k^n)*u := by noncomm_ring
    _ = u := by rw [hs,heatTelescope,one_mul]

theorem lazyNormalization : (1/2:ℚ)+8*(1/16)=1 ∧
    (2:ℚ)*(1/16)=1/8 ∧ (1/4:ℚ)*(1/4)=1/16 := by norm_num

/-- Length-squared to first absolute position moment on a centered odd interval. -/
theorem centeredInterval (r : ℕ) : (2*r+1)^2=4*(r*(r+1))+1 := by ring

/-- Abel endpoint/partial sum identity used by strip averaging. -/
theorem abelStep {R : Type*} [Ring R] (a b w x : R) :
    a*(w+x)-b*w=(a-b)*w+a*x := by noncomm_ring

/-- Bound on the Gaussian projector entry via a nonnegative scalar heat bound. -/
theorem projectorTimesHeat (p w : ℝ) (hp : |p|≤1) (hw : 0≤w) :
    |p*w| ≤ w := by
  rw [abs_mul,abs_of_nonneg hw]
  simpa using mul_le_mul_of_nonneg_right hp hw

/-- Haar single-plaquette deficit identity in rescaled Lie coordinates. -/
theorem scaledDeficit (b i u : ℝ) (hu : u=4*b*(1-(1-i)^2)) :
    b*i=u/8+b*i^2/2 := by rw [hu]; ring

/-- Exact color factor multiplying the squared face projector in the Wick kernel. -/
theorem wickColorFactor (p : ℝ) : 3*2*(4*p)^2/8^2=(3/2)*p^2 := by ring

/-- Stability of the connected covariance when means, product moment change. -/
theorem centeredDifference {R : Type*} [Ring R] (ab cd a b c d : R) :
    (ab-a*b)-(cd-c*d)=(ab-cd)-(a-c)*b-c*(b-d) := by noncomm_ring

theorem baseExponents :
    ((1/8:ℚ)/3/2=1/48) ∧ (1/16-(1/24:ℚ)=1/48) ∧
    (1/2-3*(1/8:ℚ)≥1/48) ∧ (8*(1/384:ℚ)=1/48) := by norm_num

/-- Interval-layer averaging with n^1/2 gradient cost and L proportional to n. -/
theorem intervalExponents :
    ((2/11:ℚ)/4=1/22) ∧ ((1/2:ℚ)-(5/2)*(2/11)=1/22) ∧
    (8*(1/176:ℚ)=1/22) ∧ ((1/2:ℚ)-(3/2)*(2/7)=1/14) := by norm_num

#print axioms heatTelescope
#print axioms heatHodgeSplit
#print axioms lazyNormalization
#print axioms centeredInterval
#print axioms abelStep
#print axioms projectorTimesHeat
#print axioms scaledDeficit
#print axioms wickColorFactor
#print axioms centeredDifference
#print axioms baseExponents
#print axioms intervalExponents
end D06R95Heat
