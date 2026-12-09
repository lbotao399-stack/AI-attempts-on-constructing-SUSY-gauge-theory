import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! D06 R94: finite algebra for a candidate Maxwell tangent law.
No stochastic limit, gauge fixing, Bianchi estimate, characteristic integration
by parts, or harmonic decomposition of the actual Wilson law is formalized. -/
namespace D06R94Maxwell

/-- The symbol of the lattice exterior derivative obeys d²=0. -/
theorem bianchiSymbol {R : Type*} [CommRing R] (a b c x y z : R) :
    a*(b*z-c*y)-b*(a*z-c*x)+c*(a*y-b*x)=0 := by ring

/-- The image of a longitudinal one-form is zero. -/
theorem longitudinalSymbol {R : Type*} [CommRing R] (a b c : R) :
    a*(c*b)-b*(c*a)=0 := by ring

/-- A closed two-form with a nonzero component a of the covector admits
a potential using that component as a pivot. -/
theorem pivotPotential {K : Type*} [Field K] (a b c u v w : K)
    (ha : a≠0) (h : a*w-b*v+c*u=0) :
    b*(v/a)-c*(u/a)=w := by
  field_simp [ha]
  linear_combination -h

/-- Abstract scaled Gram identity, before dividing by the nonzero
Fourier-symbol norm squared. -/
theorem exactFormGram {R : Type*} [Ring R] (d e s : R)
    (h : d*e*d=s*d) : (d*e)*(d*e)=s*(d*e) := by
  calc
    _ = (d*e*d)*e := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- Idempotence from Q²=sQ, scalar inverse centrality, and cancellation
of the nonzero scalar. The algebra permits noncommuting matrix Q. -/
theorem projectionIdempotent {R : Type*} [Ring R] (q s t : R)
    (h : q*q=s*q) (hc : q*t=t*q) (hi : t*s=1) :
    (t*q)*(t*q)=t*q := by
  calc
    _ = t*(q*t)*q := by noncomm_ring
    _ = t*(t*q)*q := by rw [hc]
    _ = t*t*(q*q) := by noncomm_ring
    _ = t*t*(s*q) := by rw [h]
    _ = t*(t*s)*q := by noncomm_ring
    _ = _ := by rw [hi,mul_one]

/-- Under the scaled Gram relation the projection onto exact forms
acts as the identity on all exact forms. -/
theorem projectionFixImage {R : Type*} [Ring R] (q d s t : R)
    (h : q*d=s*d) (hi : t*s=1) : (t*q)*d=d := by
  calc
    _ = t*(q*d) := by rw [mul_assoc]
    _ = t*(s*d) := by rw [h]
    _ = (t*s)*d := by rw [mul_assoc]
    _ = _ := by rw [hi,one_mul]

/-- Gaussian covariance normalization for a plaquette angle in the
T_a=-iσ_a/2 convention: 1−cos(|F|/(2√β)) has quadratic β-scaled
coefficient |F|²/8, i.e. variance 4 in each independent real direction.
This is only the algebra of the quadratic coefficient. -/
theorem quadraticCoefficient (F : ℝ) :
    (F/2)^2/2 = F^2/8 ∧ F^2/8 = (1/2)*(1/4)*F^2 := by
  constructor <;> ring

theorem colorNormalization :
    (4:ℚ)*(3/6)=2 ∧ (3:ℚ)*2/8=3/4 ∧ (6:ℚ)*(3/4)=9/2 := by norm_num

/-- The contribution of a harmonic component cannot satisfy a linear-in-j
strip second moment estimate for every j>0. Nonnegativity of the other
(independent centered) part is the separate analytic input. -/
theorem harmonicExcluded (v C : ℝ) (hv : 0≤v)
    (h : ∀ n : ℕ, 0<n → (n:ℝ)^2*v ≤ C*(n:ℝ)) : v=0 := by
  by_contra hne
  have hp : 0<v := lt_of_le_of_ne hv (Ne.symm hne)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C/v))
  have hn0 : 0 < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hn' : 0<n := by exact_mod_cast hn0
  have hnC : C < (n:ℝ)*v := by
    apply (div_lt_iff₀ hp).mp
    exact lt_of_le_of_lt (le_max_right _ _) hn
  have hbad := mul_lt_mul_of_pos_left hnC hn0
  nlinarith [h n hn']

#print axioms bianchiSymbol
#print axioms longitudinalSymbol
#print axioms pivotPotential
#print axioms exactFormGram
#print axioms projectionIdempotent
#print axioms projectionFixImage
#print axioms quadraticCoefficient
#print axioms colorNormalization
#print axioms harmonicExcluded
end D06R94Maxwell
