import XuGap.BufferedState

/-!
# Time-zero point insertion between two positive Euclidean time steps

The input and output are in the whole Hilbert space. The matrix elements
refer to the original continuum form. No point operator on the vacuum
without damping is used.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} {D : Submodule ℂ H} {f g : FourMomentum → ℂ}

variable (A : PointForm S.resolution.pieces) (x : Momentum)

def euclideanBound (A : PointForm S.resolution.pieces) :=
  4 * A.C * (Real.exp 1 * (A.m+2).factorial)^2

theorem euclidean_bound (u v : H) :
    ‖A.read x (S.buffered u) (S.buffered v)‖ ≤ euclideanBound A * ‖u‖ * ‖v‖ := by
  have hc := A.nonneg
  refine (A.bound _ _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (S.buffered_cost _ _) (by positivity))
    (S.buffered_cost _ _) (apply_nonneg _ _) (by positivity)).trans_eq ?_)
  unfold euclideanBound
  ring

def euclideanForm : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (((A.read x).comp S.buffered).compl₂ S.buffered)
    (euclideanBound A) (euclidean_bound A x)

variable [CompleteSpace H]

def euclideanInsert : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin (euclideanForm A x))

theorem euclideanInsert_element (u v : H) :
    ⟪u,euclideanInsert A x v⟫_ℂ = A.read x (S.buffered u) (S.buffered v) := by
  rw [euclideanInsert,ContinuousLinearMap.adjoint_inner_right,
    InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

#print axioms XuGap.euclidean_bound
#print axioms XuGap.euclideanInsert_element

end XuGap
