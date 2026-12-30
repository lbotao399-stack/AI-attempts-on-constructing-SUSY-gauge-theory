import OriginalActualNativeAdditiveAxialCurl851

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
namespace XuGap.ActualNativePathSeam948
open ActualFiniteSU2OverlapU01 ActualNativeAdditiveAxialCurl851
variable {n : ℕ} [NeZero n]

/-- Literal original AP seam sign at both orders of an elementary
square. No extra spin sign enters the gauge plaquette discrepancy. -/
theorem seam_square (x : Site n) (j i : Fin 4) :
    spinSeam x j * spinSeam (advance x j) i =
      spinSeam x i * spinSeam (advance x i) j := by
  fin_cases j <;> fin_cases i <;> simp [spinSeam, coord, advance, mul_comm]

noncomputable def pathSeam (x : Site n) : List (Fin 4) → ℂ
  | [] => 1
  | j::p => spinSeam x j * pathSeam (advance x j) p

theorem pathSeam_stokes (x : Site n) (j : Fin 4) (p : List (Fin 4)) :
    spinSeam x j * pathSeam (advance x j) p =
      pathSeam x p * spinSeam (pathEnd x p) j := by
  induction p generalizing x with
  | nil => simp [pathSeam, pathEnd]
  | cons i p ih =>
    simp only [pathSeam, pathEnd]
    rw [← mul_assoc, seam_square, advance_comm x j i, mul_assoc, ih (advance x i), ← mul_assoc]

theorem pathSeam_norm (x : Site n) (p : List (Fin 4)) : ‖pathSeam x p‖=1 := by
  induction p generalizing x with
  | nil => simp [pathSeam]
  | cons j p ih =>
    rw [pathSeam, norm_mul, ih]
    unfold spinSeam
    split <;> simp

end XuGap.ActualNativePathSeam948
#print axioms XuGap.ActualNativePathSeam948.seam_square
#print axioms XuGap.ActualNativePathSeam948.pathSeam_stokes
#print axioms XuGap.ActualNativePathSeam948.pathSeam_norm
