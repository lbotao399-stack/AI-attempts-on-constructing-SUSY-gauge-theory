import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Formal adjoints on a common dense domain and their closures. -/
noncomputable section
open scoped InnerProductSpace
namespace ChargeLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {Q S : D →ₗ[ℂ] H}

/-- Regard the actual linear map on D as an unbounded operator on H. -/
def operator (Q : D →ₗ[ℂ] H) : H →ₗ.[ℂ] H := ⟨D,Q⟩

/-- Adjoint inclusions and closed graph extensions. This need not give
equality with the maximal adjoint domain. -/
theorem closable [CompleteSpace H] (hd : Dense (D : Set H))
    (ha : ∀ u v : D, ⟪S u,(v:H)⟫_ℂ = ⟪(u:H),Q v⟫_ℂ) :
    operator Q ≤ (operator S).adjoint ∧ operator S ≤ (operator Q).adjoint ∧
    (operator Q).IsClosable ∧ (operator S).IsClosable ∧
    (operator Q).closure.IsClosed ∧ (operator S).closure.IsClosed := by
  have hadj : (operator S).IsFormalAdjoint (operator Q) := ha
  have h₁ : operator Q ≤ (operator S).adjoint := hadj.le_adjoint hd
  have h₂ : operator S ≤ (operator Q).adjoint := hadj.symm.le_adjoint hd
  have hQ := (LinearPMap.adjoint_isClosed (T := operator S) hd).isClosable.leIsClosable h₁
  have hS := (LinearPMap.adjoint_isClosed (T := operator Q) hd).isClosable.leIsClosable h₂
  exact ⟨h₁,h₂,hQ,hS,hQ.closure_isClosed,hS.closure_isClosed⟩

end ChargeLimit
