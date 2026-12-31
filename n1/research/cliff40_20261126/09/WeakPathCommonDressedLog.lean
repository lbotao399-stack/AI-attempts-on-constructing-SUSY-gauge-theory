import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WeakPathCommonDressedLog

/-- The moving-target mean has a removable factor once the flat
constant term vanishes. This is a finite coefficient identity. -/
theorem removable_mean {R : Type*} [CommRing R] (t x₁ x₂ x₃ : R) :
    t*x₁+t^2*x₂+t^3*x₃=t*(x₁+t*x₂+t^2*x₃) := by ring

/-- Evaluating the proof path at its original physical endpoint
does not change its target log. -/
theorem endpoint (ε v : ℝ) (h : ε ≠ 0) :
    ε*(v/ε)=v := by
  field_simp

/-- Combine true reference and first two analytic correction series,
then take ordinary Taylor coefficients (no source Laurent pole). -/
theorem path_grade {R : Type*} [CommRing R]
    (t a₀ a₁ a₂ b₀ b₁ c₀ : R) :
    (a₀+t*a₁+t^2*a₂)+t*(b₀+t*b₁)+t^2*c₀
       = a₀+t*(a₁+b₀)+t^2*(a₂+b₁+c₀) := by ring

/-- Independent path-radius reserve bounds the geometric cubic tail. -/
theorem tail_margin (q H : ℝ) (hq : 0≤q) (hq' : q≤1/2) (hH : 0≤H) :
    H*q^3/(1-q) ≤ 2*H*q^3 := by
  have hp : 0<1-q := by linarith
  apply (div_le_iff₀ hp).2
  have ht : 0≤H*q^3 := mul_nonneg hH (pow_nonneg hq _)
  nlinarith [mul_nonneg ht (show 0≤1-2*q by linarith)]

#print axioms removable_mean
#print axioms endpoint
#print axioms path_grade
#print axioms tail_margin
end WeakPathCommonDressedLog
