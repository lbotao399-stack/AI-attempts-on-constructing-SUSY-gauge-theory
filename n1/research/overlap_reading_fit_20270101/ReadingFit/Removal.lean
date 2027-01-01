import ReadingFit.Terms

/-! A real removable denominator. All ratios here have the common width rescaling cancelled from numerator and denominator. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

def low (q : Vector4) := omegaW q + kappa q
def high (q : Vector4) := omegaW q - kappa q
def wave (q : Vector4) (μ : Fin 4) := sin (q μ)

def pairing (x y : Vector4) := ∑ μ, x μ * y μ
def squareSum (u d : Vector4) (A : ℝ) (μ : Fin 4) := u μ + A * d μ

theorem sq_translate (u d : Vector4) (A : ℝ) :
    sq (squareSum u d A) = sq u + 2*A*pairing d u + A^2 * sq d := by
  unfold sq squareSum pairing
  rw [Finset.mul_sum, Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  ring

variable (M j : ℕ) [NeZero M] (θ : ℝ)

def factor (p : Vector4) := θ * cover M (scale M p) ^ (2*j)

def denom (p : Vector4) :=
  let q := scale M p
  let A := factor M j θ p
  let u := uRest M j θ p
  low q * (1 + sq u) + 2*A*pairing (wave q) u + A^2 * high q

def numerator (p : Vector4) (μ : Fin 4) :=
  low (scale M p) * uRest M j θ p μ + factor M j θ p * wave (scale M p) μ

omit [NeZero M] in
theorem scale_zero : scale M 0 = 0 := by ext μ; simp [scale]

theorem factor_zero : factor M j θ 0 = θ := by
  simp [factor,scale_zero,cover_zero]

theorem denom_zero : denom M j θ 0 = 2 * θ ^ 2 := by
  simp [denom,scale_zero,factor_zero,low,high,omega_zero,k_zero,pairing,wave]
  ring

theorem numerator_zero (μ : Fin 4) : numerator M j θ 0 μ = 0 := by
  simp [numerator,low,scale_zero,omega_zero,k_zero,wave]

end ReadingFit

#print axioms ReadingFit.sq_translate
#print axioms ReadingFit.scale_zero
#print axioms ReadingFit.factor_zero
#print axioms ReadingFit.denom_zero
#print axioms ReadingFit.numerator_zero
