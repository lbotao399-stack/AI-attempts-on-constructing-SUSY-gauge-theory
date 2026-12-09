import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! D06 R96. Exact finite filter and additive covariance algebra. This does
not formalize Haar integration by parts, the local Ward approximation, the
spectral theorem, or a continuum conclusion. -/
namespace D06R96Filter

def tailSum (v : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => tailSum v n + v^n

theorem telescope (v : ℝ) (n : ℕ) :
    (1-v)*tailSum v n = 1-v^n := by
  induction n with
  | zero => simp [tailSum]
  | succ n ih => rw [tailSum, mul_add, ih, pow_succ]; ring

theorem spectralFilter (h c : ℝ) (n : ℕ) (h0 : h ≠ 0) :
    h⁻¹ = h*c*tailSum (1-h^2*c) n + (1-h^2*c)^n*h⁻¹ := by
  have ht := telescope (1-h^2*c) n
  have he : h*(h*c*tailSum (1-h^2*c) n) = 1-(1-h^2*c)^n := by
    calc
      _ = (1-(1-h^2*c))*tailSum (1-h^2*c) n := by ring
      _ = _ := ht
  field_simp [h0] at *
  nlinarith [he]

/-- The ordered matrix expression preserves the two columns and chirality. -/
theorem quadraticSplit {R : Type*} [Ring R] (l g y o h k : R)
    (hg : g = h+k) : l*g*y*o = l*h*y*o+l*k*y*o := by
  rw [hg]; noncomm_ring

/-- Exact insertion subtraction in a covariance, after centering each mark. -/
theorem covarianceAddback (q1 q2 s1 s2 : ℝ) :
    q1*q2-(q1-s1)*(q2-s2) = q1*s2+s1*q2-s1*s2 := by ring

theorem coefficientBalance :
    -(1/8:ℚ)+(5/2)*(1/80)= -3/32 ∧
    (1/2:ℚ)*(1/80)-(1/2)*(1/5)= -3/32 ∧
    (1/2:ℚ)*(1/80)+2*(1/5)-1/2= -3/32 ∧
    (1/80:ℚ) < 1/5 ∧ 1/5 < (1/4:ℚ) := by norm_num

/-- Expanding the weighted divergence product rule leaves exactly the two
Ward errors and the Haar/fermion drift term. Here v is a curvature component,
a is the scaled Wilson action derivative, d the scaled derivative of v,
and b the appropriately scaled Haar/fermion drift. -/
theorem wardResidual (u v a d b P : ℝ) :
    u*v-4*P-(4*v*a-4*d-b) = (u-4*a)*v + 4*(d-P) + b := by ring

/-- The angular prefactor and quartic jet combine to an a² cost; the
additional radius^4 is the site count, not a correlation estimate. -/
theorem angularPrice (a R M : ℝ) (ha : a ≠ 0) :
    a⁻¹^2 * R^4 * M * (a*R)^4 = a^2 * R^8 * M := by
  field_simp [ha]

/-- Restricted difference-of-powers telescoping underlying the operator
Duhamel step; no commutation between the two matrices is required. -/
theorem twoStepDuhamel {A : Type*} [Ring A] (h k : A) :
    h*h - k*k = h*(h-k)+(h-k)*k := by noncomm_ring

#print axioms telescope
#print axioms spectralFilter
#print axioms quadraticSplit
#print axioms covarianceAddback
#print axioms coefficientBalance
#print axioms wardResidual
#print axioms angularPrice
#print axioms twoStepDuhamel
end D06R96Filter
