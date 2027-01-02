import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
open scoped Matrix
noncomputable section
variable {J Row:Type}[Fintype J][Fintype Row][DecidableEq J]
/-- Literal active finite-tree normal-equation solution in the old
Wilson first stationary germ. L is the original signed E1 derivative,
b is the literal E1(0,B). No independent inverse. -/
def actualOldNativeWilsonTreeLinearSolution432
    (L:Matrix Row J ℝ)(b:Row→ℝ):J→ℝ:=
  -((Lᵀ*L)⁻¹ *ᵥ (Lᵀ *ᵥ b))

theorem actualOldNativeWilsonTreeLinearGradient432
    (L:Matrix Row J ℝ)(b b':Row→ℝ)(w:J→ℝ)
    (hH:IsUnit (Lᵀ*L).det)
    (hGrad:b'=b-L*ᵥw):
    actualOldNativeWilsonTreeLinearSolution432 L b'=
      actualOldNativeWilsonTreeLinearSolution432 L b+w:=by
  rw [hGrad]
  unfold actualOldNativeWilsonTreeLinearSolution432
  rw [Matrix.mulVec_sub,Matrix.mulVec_sub,neg_sub,Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hH,Matrix.one_mulVec]
  simp [sub_eq_add_neg,add_comm]

/-- Exact active tree coordinate insertion, with the original omitted
forest coordinates forced to zero. The coarse gauge variation of the
fine links must be supported on the actual active roster. -/
def actualOldNativeWilsonTreeExtend432 {Link:Type}[DecidableEq Link]
    (S:Finset Link)(a:↥S→ℝ):Link→ℝ:=fun e=>if h:e∈S then a ⟨e,h⟩ else 0

theorem actualOldNativeWilsonTreeExtendGradient432 {Link:Type}[DecidableEq Link]
    (S:Finset Link)(a b:↥S→ℝ)(w:Link→ℝ)
    (hW:∀e∉S,w e=0)(hB:∀e:↥S,b e=w e.val):
    actualOldNativeWilsonTreeExtend432 S (a+b)=actualOldNativeWilsonTreeExtend432 S a+w:=by
  funext e
  by_cases he:e∈S
  · simp [actualOldNativeWilsonTreeExtend432,he,hB]
  · simp [actualOldNativeWilsonTreeExtend432,he,hW e he]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWilsonTreeLinearGradient432
#print axioms Step17Source.Occupied.Marked.actualOldNativeWilsonTreeExtendGradient432
