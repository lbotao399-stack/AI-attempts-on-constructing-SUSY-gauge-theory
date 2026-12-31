import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace DeterministicWardChebyshev

/-- The two exponential scalar terms solve the same Chebyshev recurrence. -/
theorem recurrence (q p x y : ℝ) (h : q*p=1) :
    (q+p)*(q*x+p*y)-(x+y)=q^2*x+p^2*y := by
  calc
    _ = q^2*x+p^2*y+(q*p-1)*(x+y) := by ring
    _ = _ := by rw [h]; ring

/-- The actual acceleration ratio identifies z0=(q+1/q)/2. -/
theorem z0_identity (g : ℝ) (hg : 0<g) (h10 : g<10) :
    let q := (10-g)/(10+g)
    (100+g^2)/(100-g^2)=(q+1/q)/2 := by
  dsimp
  have h1 : 10+g ≠ 0 := by linarith
  have h2 : 10-g ≠ 0 := by linarith
  have h3 : 100-g^2 ≠ 0 := by nlinarith
  field_simp
  <;> ring

/-- Polynomial residual identity implies the exact dressed inverse
when using the actual ordered inverse and one-sided inverse. -/
theorem residual_factor {R : Type*} [Ring R] (H P S J : R)
    (hs : H*S=1-P) (hj : J*H=1) : S=J*(1-P) := by
  rw [←hs,←mul_assoc,hj,one_mul]

#print axioms recurrence
#print axioms z0_identity
#print axioms residual_factor
end DeterministicWardChebyshev
