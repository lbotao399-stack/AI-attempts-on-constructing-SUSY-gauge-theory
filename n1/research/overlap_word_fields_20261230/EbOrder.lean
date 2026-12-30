import EbClaim
import GoT.Lib.Labels

/-! The weak time identity and the asymmetric scalar version of (3) to (5).
The orders on the ket and bra are kept independent. -/
noncomputable section
open scoped SchwartzMap InnerProductSpace
open GoT GoT.Theory
namespace InsertionEstimate

def WeakTime (T : Theory) (B : MatrixForm T) : Prop :=
  ∀ V f v w, B V f v (T.U.energy 1 w) =
    B V f (T.U.energy 1 v) w + Complex.I * B V (dt 0 f) v w

def Bilateral (T : Theory) (B : MatrixForm T) (V : T.L) (N m : ℕ) : Prop :=
  ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (h : Test) v w,
    ‖B V h v w‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h *
      ‖(T.U.energy N v : T.H)‖ * ‖(T.U.energy m w : T.H)‖

def Shifted (T : Theory) (B : MatrixForm T) (V : T.L) (N m k : ℕ) : Prop :=
  ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (h : Test) v w,
    ‖B V h v (T.U.energy k w)‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h *
      ‖(T.U.energy (N+k) v : T.H)‖ * ‖(T.U.energy m w : T.H)‖

def GraphOrder (T : Theory) (B : MatrixForm T) (V : T.L) (N k : ℕ) : Prop :=
  ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧ ∀ (h : Test) v w,
    ‖B V h v (T.U.energy k w)‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h *
      ‖(T.U.energy (N+k) v : T.H)‖ * ‖(w : T.H)‖

def OrderClaim : Prop :=
  ∀ {T : Theory} {B : MatrixForm T}, T.U.SpectrumIn forwardCone → WeakTime T B →
    ∀ V N m, Bilateral T B V N m → ∀ k, GraphOrder T B V (N+m) k

def ScalarClaim : Prop :=
  ∀ {T : Theory} {B : MatrixForm T}, T.U.SpectrumIn forwardCone → WeakTime T B →
    (∀ V, ∃ N m, Bilateral T B V N m) → ScalarBound T B

def FieldClaim : Prop :=
  ∀ {T : Theory} {B : MatrixForm T}, ScalarBound T B →
    (∀ V h v w, B V h v w = ⟪(w : T.H),(T.field V h v : T.H)⟫_ℂ) → FieldReconstruction.Bound T

#print axioms InsertionEstimate.WeakTime
#print axioms InsertionEstimate.Bilateral
#print axioms InsertionEstimate.Shifted
#print axioms InsertionEstimate.GraphOrder
#print axioms InsertionEstimate.OrderClaim
#print axioms InsertionEstimate.ScalarClaim
#print axioms InsertionEstimate.FieldClaim
end InsertionEstimate
