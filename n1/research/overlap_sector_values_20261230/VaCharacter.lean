import VcEnd
import VacuumChart

/-!
# A scalar multiplicative character of the spin cover is trivial
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

open VacuumBalance

theorem character_trivial (J : SL2 → ℂ) (n : ∀ A, J A ≠ 0)
    (m : ∀ A B, J (A*B) = J A * J B) (A : SL2) : J A = 1 := by
  have u (z : ℂ) : J (upper z) = 1 := by
    let x := z/3
    have k := congrArg J (upper_scale x)
    rw [show 4*x = x+z by unfold x; ring,upper_add,m,m,m] at k
    exact mul_left_cancel₀ (n _ : J (upper x) ≠ 0)
      (mul_right_cancel₀ (n diag) (by rw [mul_one,← k,mul_comm]))
  have l (z : ℂ) : J (lower z) = 1 := by
    let x := z/3
    have k := congrArg J (lower_scale x)
    rw [show 4*x = x+z by unfold x; ring,lower_add,m,m,m] at k
    exact mul_left_cancel₀ (n _ : J (lower x) ≠ 0)
      (mul_left_cancel₀ (n diag) (by rw [mul_one,← k,mul_comm]))
  have cell (B : SL2) (h : B.1 1 0 ≠ 0) : J B = 1 := by
    rw [VacuumBalance.split B h,m,m,u,l,u,one_mul,one_mul]
  by_cases h : A.1 1 0 = 0
  · have p := cell _ (move_chart _ h)
    rwa [m,l,one_mul] at p
  exact cell _ h

#print axioms SectorValue.character_trivial
end SectorValue
