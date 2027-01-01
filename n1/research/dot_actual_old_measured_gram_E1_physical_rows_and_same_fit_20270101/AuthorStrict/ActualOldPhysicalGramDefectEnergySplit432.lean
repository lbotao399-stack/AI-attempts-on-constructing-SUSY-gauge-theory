import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact finite correction identity for the two genuine defects.
No claim of their smallness is built into the algebra. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
variable {F C D : Type*} [Fintype F] [Fintype C] [Fintype D] [DecidableEq C]

theorem actualOldPhysicalGramDefectEnergySplit432
    (M:Matrix F C ℝ)(N:Matrix D C ℝ)(e:F→ℝ)(E:C→ℝ):
    e ⬝ᵥ e - E ⬝ᵥ E = (e-M*ᵥE)⬝ᵥ(e-M*ᵥE) + (N*ᵥE)⬝ᵥ(N*ᵥE)
      + 2*(E⬝ᵥ(Mᵀ*ᵥe-E)) - E⬝ᵥ((Mᵀ*M+Nᵀ*N-1)*ᵥ E) := by
  have hc : e ⬝ᵥ (M*ᵥE) = E⬝ᵥ(Mᵀ*ᵥe) := (Matrix.dotProduct_transpose_mulVec M E e).symm
  have hq : (M*ᵥE)⬝ᵥ(M*ᵥE) + (N*ᵥE)⬝ᵥ(N*ᵥE) = E⬝ᵥ((Mᵀ*M+Nᵀ*N)*ᵥE) := by
    rw [← Matrix.dotProduct_transpose_mulVec M E (M*ᵥE),
      ← Matrix.dotProduct_transpose_mulVec N E (N*ᵥE)]
    simp only [Matrix.mulVec_mulVec]
    rw [← dotProduct_add, ← Matrix.add_mulVec]
  have hd : E⬝ᵥ((Mᵀ*M+Nᵀ*N-1)*ᵥ E) = E⬝ᵥ((Mᵀ*M+Nᵀ*N)*ᵥ E) - E⬝ᵥ E := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (M*ᵥE) e, hc, hd, dotProduct_sub]
  linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalGramDefectEnergySplit432
