import IndexTransport.Frames

/-! A boundary multiplier changes exactly the links crossing the positive seam. -/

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

def edge (z : ℂ) (μ : Fin 4) (x : Site n) : ℂ :=
  if (coord x μ).val + 1 = n then z else 1

def boundary (n : ℕ) (z : ℂ) (μ : Fin 4) : Op n :=
  Matrix.diagonal (fun x => edge z μ x.1)

theorem boundary_one (μ : Fin 4) : boundary n 1 μ = 1 := by
  simp [boundary,edge,Matrix.diagonal_one]

theorem boundary_comm (μ ν : Fin 4) (z w : ℂ) :
    Commute (boundary n z μ) (boundary n w ν) := by
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  simp_rw [mul_comm]

theorem boundary_spin (μ : Fin 4) (z : ℂ) (M : SpinM) :
    Commute (liftSpin (n:=n) M) (boundary n z μ) := by
  change _ * _ = _ * _
  ext a b
  rw [boundary,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [liftSpin]
  split
  · next h => rw [h.1,mul_comm]
  · simp

theorem boundary_shift [NeZero n] (U : Config n) {μ ν : Fin 4} (h : μ ≠ ν) (z : ℂ) :
    Commute (shift U μ) (boundary n z ν) := by
  change _ * _ = _ * _
  ext a b
  rw [boundary,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [shift]
  split
  · next u => rw [u.1,edge,edge,advance_coord_other a.1 μ ν h,mul_comm]
  · simp

end IndexTransport

#print axioms IndexTransport.boundary_one
#print axioms IndexTransport.boundary_comm
#print axioms IndexTransport.boundary_spin
#print axioms IndexTransport.boundary_shift
