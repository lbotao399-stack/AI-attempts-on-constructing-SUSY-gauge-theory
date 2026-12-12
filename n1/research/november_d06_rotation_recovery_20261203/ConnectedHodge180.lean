import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/- Finite R180 algebra. Signed Haar integration, spectral locality,
   and the D06 limiting theory are not formalized here. -/
namespace D06ConnectedHodge180

theorem smooth_reciprocal_split (P x F J : ℚ) (hx : x ≠ 0) :
    P*F*J/x = P*J/x-P*((1-F)/x)*J := by
  field_simp [hx]; ring

theorem signed_mixed_centered (x y a b ab : ℚ) :
    (x-a)*(y-b)-(ab-a*b) = x*y-a*y-b*x+2*a*b-ab := by ring

theorem reversed_adjoint_sign (x a b : ℚ) :
    -( -(x+a) ) + b = x+a+b := by ring

section Operators
variable {R : Type*} [Ring R]

theorem twice_inverse_reversed (X E J M : R) :
    -((-X*J*X)*E*X+X*M*X+X*E*(-X*J*X)) =
      X*J*X*E*X+X*E*X*J*X-X*M*X := by noncomm_ring

theorem inverse_first_difference (A R₀ R₁ : R) (h : R₀*(A*R₁)=R₀-R₁) :
    R₁ = R₀-R₀*A*R₁ := by
  rw [mul_assoc,h,sub_sub_cancel]
end Operators

theorem three_bridge_product (x y z M : ℚ)
    (hx : 0≤x) (hy : 0≤y) (hM : 0≤M) (h1 : x≤M) (h2 : z≤M) :
    x*y*z≤M^2*y := by
  calc
    _ ≤ (x*y)*M := mul_le_mul_of_nonneg_left h2 (mul_nonneg hx hy)
    _ = (x*M)*y := by ring
    _ ≤ (M*M)*y := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 hM) hy
    _ = _ := by ring

theorem two_residue_powers (v : ℚ) (i j q : ℕ)
    (hi : 1≤i) (hj : 1≤j) (h : i+j=q+1) :
    v^(i-1)*v^(j-1)=v^(q-1) := by
  rw [←pow_add]
  have hh : i-1+(j-1)=q-1 := by omega
  rw [hh]

def fall4 (n : ℚ) : ℚ := n*(n-1)*(n-2)*(n-3)/24

theorem plaquette_spin_count (n : ℚ) :
    fall4 (2*n)-2*(2*fall4 n+fall4 (n+2)+fall4 (n+1)) =
       n*(n-1)*(2*n^2-4*n-3)/6 := by unfold fall4; ring

theorem clifford_roster_nonzero (n : ℕ) (hn : 2≤n) :
    ((n:ℚ)*((n:ℚ)-1)*(2*(n:ℚ)^2-4*(n:ℚ)-3)/6) ≠ 0 := by
  by_cases h : n=2
  · subst n
    norm_num
  have h3 : 3≤n := by omega
  have hr : (3:ℚ) ≤ (n:ℚ) := by exact_mod_cast h3
  have hp : 0 < 2*(n:ℚ)^2-4*(n:ℚ)-3 := by
    nlinarith [sq_nonneg ((n:ℚ)-3)]
  have hnQ : 0<(n:ℚ) := by linarith
  have hnQ' : 0<(n:ℚ)-1 := by linarith
  positivity

theorem flat_symbol_factorization (r z : ℚ) (hr : r≠0) (hz : z≠0) :
    r+1/r-z-1/z = (1-r*z)*(1-r/z)/r := by
  field_simp [hr,hz]; ring

#print axioms smooth_reciprocal_split
#print axioms signed_mixed_centered
#print axioms reversed_adjoint_sign
#print axioms twice_inverse_reversed
#print axioms inverse_first_difference
#print axioms three_bridge_product
#print axioms two_residue_powers
#print axioms plaquette_spin_count
#print axioms clifford_roster_nonzero
#print axioms flat_symbol_factorization
end D06ConnectedHodge180
