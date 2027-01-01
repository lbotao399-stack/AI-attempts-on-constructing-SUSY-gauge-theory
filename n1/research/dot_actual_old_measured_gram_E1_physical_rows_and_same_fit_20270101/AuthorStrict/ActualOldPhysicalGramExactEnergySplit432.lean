import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact real square completion on the complete native row, not a
perturbation estimate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
variable {F C D : Type*} [Fintype F] [Fintype C] [Fintype D] [DecidableEq C]

theorem actualOldPhysicalGramExactEnergySplit432
    (M:Matrix F C ℝ)(N:Matrix D C ℝ)(e:F→ℝ)(E:C→ℝ)
    (hGram:Mᵀ*M+Nᵀ*N=1)(hE:Mᵀ *ᵥ e=E):
    e ⬝ᵥ e - E ⬝ᵥ E = (e-M*ᵥE)⬝ᵥ(e-M*ᵥE) + (N*ᵥE)⬝ᵥ(N*ᵥE) := by
  have hcross : e ⬝ᵥ (M*ᵥE) = E⬝ᵥE := by
    rw [← Matrix.dotProduct_transpose_mulVec M E e, hE]
  have hquad : (M*ᵥE)⬝ᵥ(M*ᵥE) + (N*ᵥE)⬝ᵥ(N*ᵥE) = E⬝ᵥE := by
    rw [← Matrix.dotProduct_transpose_mulVec M E (M*ᵥE),
      ← Matrix.dotProduct_transpose_mulVec N E (N*ᵥE)]
    simp only [Matrix.mulVec_mulVec]
    rw [← dotProduct_add, ← Matrix.add_mulVec, hGram, Matrix.one_mulVec]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (M*ᵥE) e, hcross]
  linarith

theorem actualOldPhysicalGramEnergyMonotone432
    (M:Matrix F C ℝ)(N:Matrix D C ℝ)(e:F→ℝ)(E:C→ℝ)
    (hGram:Mᵀ*M+Nᵀ*N=1)(hE:Mᵀ *ᵥ e=E):
    E ⬝ᵥ E ≤ e ⬝ᵥ e := by
  have h:=actualOldPhysicalGramExactEnergySplit432 M N e E hGram hE
  have h1 : 0 ≤ (e-M*ᵥE)⬝ᵥ(e-M*ᵥE) := by unfold dotProduct; exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
  have h2 : 0 ≤ (N*ᵥE)⬝ᵥ(N*ᵥE) := by unfold dotProduct; exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
  linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalGramExactEnergySplit432
#print axioms Step17Source.Occupied.Marked.actualOldPhysicalGramEnergyMonotone432
