import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
noncomputable section
variable {J Row:Type}[Fintype J][Fintype Row][DecidableEq J]
/-- The literal original Wilson cubic force: LᵀE2 plus the E1
contracted derivative of E2, on every actual active fine coordinate.
The same physical row and color slot occur in both summands. -/
def actualOldNativeWilsonCartanForce432
    (L:Matrix Row J ℝ)(E1 E2:Row→ℝ)(D2:Row→J→ℝ):J→ℝ:=
  fun j=>∑i:Row,(L i j*E2 i+E1 i*D2 i j)

/-- On one fixed native Cartan color, the genuine commutator row E2
vanishes, and the derivative of its SAME color component is zero.
These are physical row premises to be supplied from actual WL/noise
Taylor, not an assumed A2 matrix. Then the literal full force vanishes. -/
theorem actualOldNativeWilsonCartanForceZero432
    (L:Matrix Row J ℝ)(E1 E2:Row→ℝ)(D2:Row→J→ℝ)(color:Row→Fin 3)(c:Fin 3)
    (hE1:∀i,color i≠c→E1 i=0)
    (hE2:∀i,E2 i=0)
    (hD2:∀i j,color i=c→D2 i j=0):
    actualOldNativeWilsonCartanForce432 L E1 E2 D2=0:=by
  funext j
  unfold actualOldNativeWilsonCartanForce432
  simp only [hE2,mul_zero,zero_add,Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h:color i=c
  · rw [hD2 _ _ h,mul_zero]
  · rw [hE1 _ h,zero_mul]

theorem actualOldNativeWilsonCartanA2Zero432
    (L:Matrix Row J ℝ)(E1 E2:Row→ℝ)(D2:Row→J→ℝ)(color:Row→Fin 3)(c:Fin 3)
    (hE1:∀i,color i≠c→E1 i=0)
    (hE2:∀i,E2 i=0)
    (hD2:∀i j,color i=c→D2 i j=0):
    -((Lᵀ*L)⁻¹ *ᵥ actualOldNativeWilsonCartanForce432 L E1 E2 D2)=0:=by
  rw [actualOldNativeWilsonCartanForceZero432 L E1 E2 D2 color c hE1 hE2 hD2,Matrix.mulVec_zero,neg_zero]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWilsonCartanForceZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeWilsonCartanA2Zero432
