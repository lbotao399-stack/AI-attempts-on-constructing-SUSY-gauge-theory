import SeaDisk.ModeFactor
import BoundaryWords.SpectralShare

/-! Each massive occupation times the physical polynomial is a polynomial with nonnegative coefficients, including zero and unit modes. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open scoped ComplexOrder
variable {x m : ℝ}

def Indicator (x : ℝ) (P Q : ℂ[X]) : Prop :=
  Bright Q ∧ massQuad x * Q = C ((1-x:ℝ):ℂ) * (X^2 * P)

theorem indicator_exists (u : x ∈ Set.Icc (0:ℝ) 1) (d : massQuad x ∣ P^4)
    (h : Mirrored P) (a : Axial P) (w : 0 ≤ P.eval 1) : ∃ Q, Indicator x P Q := by
  rcases u.1.eq_or_lt with rfl|t
  · exact ⟨P,bright_axis h a w,by simp [massQuad]⟩
  rcases u.2.eq_or_lt with rfl|e
  · exact ⟨0,fun j => by simp,by simp⟩
  obtain ⟨z,g,R,rfl⟩ := paired_factor t e d h
  refine ⟨X^2*R,(bright_X.pow 2).mul (bright_remainder h a w),?_⟩
  rw [g]
  ring

theorem Indicator.value (u : x ∈ Set.Icc (0:ℝ) 1) (p : 0 < m) (h : Indicator x P Q) :
    Q.eval (m:ℂ) = (BoundaryWords.occupied m x:ℂ) * P.eval (m:ℂ) := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (BoundaryWords.factor_strict p u).ne')
  have t := congrArg (Polynomial.eval (m:ℂ)) h.2
  rw [eval_mul,quad_real,eval_mul,eval_mul,eval_pow,eval_X,eval_C] at t
  rw [t,BoundaryWords.occupied,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_pow,← mul_assoc (BoundaryWords.massFactor x m:ℂ),mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr (BoundaryWords.factor_strict p u).ne')]
  ring

#print axioms SeaDisk.Indicator
#print axioms SeaDisk.indicator_exists
#print axioms SeaDisk.Indicator.value

end SeaDisk
end
