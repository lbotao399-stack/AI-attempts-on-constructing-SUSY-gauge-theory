import IndexTransport.Boundary

/-! Unitary seam phases and their action on the actual shifts. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

variable {n : ℕ}

def Circular (z : Fin 4 → ℂ) : Prop := ∀ μ, star (z μ) * z μ = 1

def changed [NeZero n] (U : Config n) (z : Fin 4 → ℂ) (μ : Fin 4) : Op n :=
  boundary n (z μ) μ * shift U μ

variable {z : Fin 4 → ℂ} (p : Circular z) (μ : Fin 4)
include p

theorem left :
    star (boundary n (z μ) μ) * boundary n (z μ) μ = 1 := by
  ext a b
  rw [boundary, Matrix.mul_diagonal, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  by_cases e : a = b
  · subst b
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    unfold edge
    split
    · exact p μ
    · simp
  · simp [Matrix.diagonal_apply_ne _ (Ne.symm e), Matrix.one_apply_ne e]

theorem right :
    boundary n (z μ) μ * star (boundary n (z μ) μ) = 1 :=
  Matrix.mul_eq_one_comm.mp (left p μ)

variable [NeZero n] (U : Config n)

theorem changedL : star (changed U z μ) * changed U z μ = 1 := by
  rw [changed, star_mul, mul_assoc, ← mul_assoc (star (boundary _ _ _)),
    left p μ, one_mul, actual_shift_unitaryL]

theorem changedR : changed U z μ * star (changed U z μ) = 1 :=
  Matrix.mul_eq_one_comm.mp (changedL p μ U)

end IndexTransport

#print axioms IndexTransport.left
#print axioms IndexTransport.right
#print axioms IndexTransport.changedL
#print axioms IndexTransport.changedR
