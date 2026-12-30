import FdClaim

/-! Scalar energy estimates on smooth vectors, with no reference to a field operator.
The two vector arguments are the ket followed by the bra. -/
noncomputable section
open scoped SchwartzMap InnerProductSpace
open GoT GoT.Theory
namespace InsertionEstimate

abbrev MatrixForm (T : Theory) :=
  T.L →ₗ[ℂ] Test →ₗ[ℂ] T.U.smooth →ₗ[ℂ] T.U.smooth →ₛₗ[starRingEnd ℂ] ℂ

def ScalarBound (T : Theory) (B : MatrixForm T) : Prop :=
  ∀ V, ∃ (N : ℕ) (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (h : Test) v w,
    ‖B V h v w‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h *
      ‖(T.U.energy N v : T.H)‖ * ‖(w : T.H)‖

#print axioms InsertionEstimate.MatrixForm
#print axioms InsertionEstimate.ScalarBound
end InsertionEstimate
