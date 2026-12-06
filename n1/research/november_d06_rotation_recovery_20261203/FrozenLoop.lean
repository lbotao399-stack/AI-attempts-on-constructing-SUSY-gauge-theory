import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace FrozenLoop

theorem covariance_split (eAB eL eA eB : ℝ) :
    (eAB+eL)-eA*eB=eL+(eAB-eA*eB) := by ring

theorem tagged_mixture_covariance (t c₁ c₂ a₁ a₂ b₁ b₂ : ℝ) :
    t*(c₁+a₁*b₁)+(1-t)*(c₂+a₂*b₂)
      -(t*a₁+(1-t)*a₂)*(t*b₁+(1-t)*b₂)
      = t*c₁+(1-t)*c₂+t*(1-t)*(a₁-a₂)*(b₁-b₂) := by ring

theorem symmetric_relative_cubic (h c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ((c₀+c₁*h+c₂*h^2+c₃*h^3+c₄*h^4)
       +(c₀+c₁*(-h)+c₂*(-h)^2+c₃*(-h)^3+c₄*(-h)^4))/2
      = c₀+c₂*h^2+c₄*h^4 := by ring

theorem offdiagonal_zero (b : ℝ) (h : b = -b) : b = 0 := by linarith

theorem isotropic_diagonal (b t₁ t₂ t₃ t₄ : ℝ) :
    b*t₁+b*t₂+b*t₃+b*t₄=b*(t₁+t₂+t₃+t₄) := by ring

theorem physical_fourth_remainder_scale (a v m : ℝ) :
    a^2*v*a^4*m=a^2*(a^4*v)*m := by ring

theorem source_chain_contact (a x f g : ℝ) :
    x*(a*f/x)*(a*g/x)=a^2*f*g/x := by
  by_cases h:x=0
  · simp [h]
  · field_simp

#print axioms covariance_split
#print axioms tagged_mixture_covariance
#print axioms symmetric_relative_cubic
#print axioms offdiagonal_zero
#print axioms isotropic_diagonal
#print axioms physical_fourth_remainder_scale
#print axioms source_chain_contact
end FrozenLoop
