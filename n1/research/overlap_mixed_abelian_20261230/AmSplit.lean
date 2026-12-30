import AmTwist

/-!
# Even and odd projections on field polynomials
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

def positive (T : Theory) (A : Module.End ℂ T.U.smooth) :=
  (2:ℂ)⁻¹ • (A + twist T A)

def negative (T : Theory) (A : Module.End ℂ T.U.smooth) :=
  A - positive T A

theorem positive_twist (T : Theory) (A : Module.End ℂ T.U.smooth) :
    twist T (positive T A) = positive T A := by
  change lo T (-1) * ((2:ℂ)⁻¹ • (A + twist T A)) * lo T (-1) = _
  rw [mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
  change (2:ℂ)⁻¹ • (twist T A + twist T (twist T A)) = _
  rw [involution,add_comm]
  rfl

theorem negative_twist (T : Theory) (A : Module.End ℂ T.U.smooth) :
    twist T (negative T A) = -negative T A := by
  have e : positive T A + positive T A = A + twist T A := by
    rw [← two_smul ℂ,positive,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have l : twist T A = positive T A + positive T A - A := by rw [e];abel
  change lo T (-1) * (A - positive T A) * lo T (-1) = _
  rw [mul_sub,sub_mul]
  change twist T A - twist T (positive T A) = -(A-positive T A)
  rw [positive_twist,l]
  abel

theorem positive_adj {A D : Module.End ℂ T.U.smooth} (h : IsAdj A D) :
    IsAdj (positive T A) (positive T D) := by
  have e : IsAdj (A + twist T A) (D + twist T D) := by
    intro v w
    simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_right,inner_add_left,
      h v w,twist_adj h v w]
  have x : conj ((2:ℂ)⁻¹) = (2:ℂ)⁻¹ := by rw [map_inv₀,show conj (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]
  have y := e.smul ((2:ℂ)⁻¹)
  rw [x] at y
  exact y

#print axioms MixedVacuum.positive
#print axioms MixedVacuum.negative
#print axioms MixedVacuum.positive_twist
#print axioms MixedVacuum.negative_twist
#print axioms MixedVacuum.positive_adj
end MixedVacuum
