import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite identities only: no Wilson measure estimate, projection counting, moment
bound, transfer positivity, pressure limit, or D06 closure is postulated here. -/
namespace D06R92

/-- One incidence contributes half of its squared difference minus half
of its oriented density difference to the local Wilson anticommutator. -/
theorem edgeWilson (x y t : ℝ) :
    x-t = ((x+y-2*t)-(y-x))/2 := by ring

theorem localSplit (m x kinetic edge lap div : ℝ)
    (hw : kinetic = (edge-lap)/2) :
    (2*m*x+kinetic+div)/4 = m*x/2+edge/8-lap/8+div/4 := by rw [hw]; ring

theorem gradientGram (x y t : ℝ) (h : t*t ≤ x*y) :
    (x-y)^2 ≤ 2*(x+y)*(x+y-2*t) := by
  nlinarith [sq_nonneg (x+y-2*t)]

/-- With A=m+W, K anti-Hermitian, the order of the two products matters. -/
theorem conjugateProducts {R : Type*} [Ring R] (A K : R) :
    (A-K)*(A+K)-(A+K)*(A-K) = (A*K-K*A)+(A*K-K*A) := by noncomm_ring

/-- First resolvent identity with the two-sided inverses on the correct sides. -/
theorem resolvent {R : Type*} [Ring R] (M P Q Q' : R)
    (h : M*Q=1) (h' : Q'*P=1) :
    M-P = -(M*(Q-Q')*P) := by rw [mul_sub, sub_mul, h, one_mul, mul_assoc, h', mul_one, neg_sub]

/-- Chirality on the local commutator trace gives the half difference. -/
theorem halfDifference (a b : ℝ) (h : b = -a) : a = (a-b)/2 := by rw [h]; ring

/-- Endpoint of the primitive of (u-C*t)^2; u=√ρ, C>0 and t=u/(2C).
This is an algebraic layer-cake coefficient, not the spatial trace estimate. -/
theorem layerPrimitive (u C t : ℝ) (h : 2*C*t=u) :
    24*C*(u^2*t-u*C*t^2+C^2*t^3/3)=7*u^3 := by rw [←h]; ring

theorem bandWeight (q d : ℚ) (hq : q≠0) (hd : q+d≠0) :
    1/q-1/(q+d) = d/(q*(q+d)) := by field_simp; ring

theorem exponents :
    ((15:ℚ)/16-3/2 = -9/16) ∧
    ((1:ℚ)/2 / (8+2*(1/2)) = 1/18) ∧ ((15:ℚ)/16/2 = 15/32) := by norm_num

/-- Two-dimensional Bessel/Cauchy Gram determinant certificate. -/
theorem pairGram (a b c d : ℝ) :
    (a*c+b*d)^2 ≤ (a^2+b^2)*(c^2+d^2) := by nlinarith [sq_nonneg (a*d-b*c)]

/-- Intermediate projection density: 0≤r≤h implies r²≤h r,
and hence the square may be summed with any proved mean bound. -/
theorem projectionMoment (r h : ℝ) (hr : 0≤r) (hh : r≤h) :
    r*r ≤ h*r := mul_le_mul_of_nonneg_right hh hr

/-- Per positive transfer spectral pair: lag contribution ≤ its zero-phase value. -/
theorem lagMaximum (w phase : ℝ) (hw : 0≤w) (hp : phase≤1) :
    w*phase ≤ w := by nlinarith [mul_nonneg hw (sub_nonneg.mpr hp)]

/-- Four neighboring four-cells each receive one quarter of a plaquette. -/
theorem plaquetteIncidence (p : ℝ) : p/4+p/4+p/4+p/4=p := by ring

/-- Conjugating a singular-band sandwich with D=γ₅H and D†=Hγ₅. -/
theorem chiralSandwich {R : Type*} [Semigroup R] (g H P : R) :
    (g*H)*P*(H*g)=g*(H*P*H)*g := by simp only [mul_assoc]

/-- Exponents in the selected-mass mixed estimate for the *complete* scalar. -/
theorem fullBandExponents :
    ((3:ℚ)/4*(3/4)=9/16) ∧ ((15:ℚ)/16-2*(9/16) = -3/16) := by norm_num

/-- Free four-direction Wilson denominator, u_i=1-cos(p_i). -/
theorem freeDenominator (m a b c d : ℝ) :
    (m+(a+b+c+d))^2 +
    (2*a-a^2)+(2*b-b^2)+(2*c-c^2)+(2*d-d^2) =
    m^2+2*(1+m)*(a+b+c+d)+2*(a*b+a*c+a*d+b*c+b*d+c*d) := by ring

/-- Trace of C² bounded by M tr C on each positive spectral value. -/
theorem frobeniusMode (v M : ℝ) (hv : 0≤v) (hM : v≤M) :
    v^2 ≤ M*v := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hM hv

theorem greenBudget :
    ((1:ℚ)/2 - 1 = -1/2) ∧ ((1:ℚ)+2=3) ∧
    (1/(2:ℚ) = 1/3+1/6) := by norm_num

/-- Algebra after integration by parts and Cauchy-Schwarz:
g=E|∇F|², l=E(LF)², v=Var(F). If g≥g₀≥0, l≤l₀, then
g₀²≤v l₀. Neither the analytic IBP nor the estimate on l is asserted here. -/
theorem steinLower (g g₀ l l₀ v : ℝ) (hg₀ : 0≤g₀)
    (hg : g₀≤g) (hv : 0≤v) (hcs : g^2≤v*l) (hl : l≤l₀) :
    g₀^2≤v*l₀ := calc
  g₀^2 ≤ g^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hg) (add_nonneg (hg₀.trans hg) hg₀)]
  _ ≤ v*l := hcs
  _ ≤ v*l₀ := mul_le_mul_of_nonneg_left hl hv

/-- Summing the real sine and cosine profiles avoids the factor-of-two
exception at self-conjugate momenta. This is the unnormalized pair identity. -/
theorem realPairModulation (c s u v : ℝ) (h : c^2+s^2=1) :
    (c*u-s*v)^2+(s*u+c*v)^2=u^2+v^2 := by
  calc
    _ = (c^2+s^2)*(u^2+v^2) := by ring
    _ = _ := by rw [h, one_mul]

#print axioms steinLower
#print axioms realPairModulation
#print axioms freeDenominator
#print axioms frobeniusMode
#print axioms greenBudget
#print axioms chiralSandwich
#print axioms fullBandExponents
#print axioms edgeWilson
#print axioms localSplit
#print axioms gradientGram
#print axioms conjugateProducts
#print axioms resolvent
#print axioms halfDifference
#print axioms layerPrimitive
#print axioms bandWeight
#print axioms exponents
#print axioms pairGram
#print axioms projectionMoment
#print axioms lagMaximum
#print axioms plaquetteIncidence
end D06R92
