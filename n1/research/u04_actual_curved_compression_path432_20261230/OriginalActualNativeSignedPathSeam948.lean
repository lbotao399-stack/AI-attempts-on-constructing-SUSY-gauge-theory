import OriginalActualNativePathSeam948
import OriginalActualNativeSignedPathStokes948

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
namespace XuGap.ActualNativeSignedPathSeam948
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativePathSeam948 ActualNativeSignedPathStokes948
variable {n : ℕ} [NeZero n]

def signedSeam (x : Site n) : Step → ℂ
  | .inl j => spinSeam x j
  | .inr j => spinSeam (retreat x j) j

omit [NeZero n] in
theorem spinSeam_sq (x : Site n) (j : Fin 4) : spinSeam x j*spinSeam x j=1 := by
  unfold spinSeam
  split <;> norm_num

/-- The negative-step seam is the actual inverse sign of the
preceding stored positive link, here equal to the same sign. -/
theorem signedSeam_square (x : Site n) (s t : Step) :
    signedSeam x s*signedSeam (stepEnd x s) t =
      signedSeam x t*signedSeam (stepEnd x t) s := by
  rcases s with j|j <;> rcases t with i|i
  · exact seam_square x j i
  · simp only [signedSeam, stepEnd]
    by_cases h : i=j
    · subst i
      rw [retreat_advance, spinSeam_sq, spinSeam_sq]
    · fin_cases j <;> fin_cases i <;> simp_all [spinSeam, coord, advance, retreat, mul_comm]
  · simp only [signedSeam, stepEnd]
    by_cases h : i=j
    · subst i
      rw [retreat_advance, spinSeam_sq, spinSeam_sq]
    · fin_cases j <;> fin_cases i <;> simp_all [spinSeam, coord, advance, retreat, mul_comm]
  · simp only [signedSeam, stepEnd]
    fin_cases j <;> fin_cases i <;> simp [spinSeam, coord, retreat, mul_comm]

noncomputable def signedPathSeam (x : Site n) : List Step → ℂ
  | [] => 1
  | s::p => signedSeam x s*signedPathSeam (stepEnd x s) p

theorem signedPathSeam_stokes (x : Site n) (s : Step) (p : List Step) :
    signedSeam x s*signedPathSeam (stepEnd x s) p =
      signedPathSeam x p*signedSeam (endSigned x p) s := by
  induction p generalizing x with
  | nil => simp [signedPathSeam, endSigned]
  | cons t p ih =>
    simp only [signedPathSeam, endSigned]
    rw [← mul_assoc, signedSeam_square, signed_step_comm x s t,
      mul_assoc, ih (stepEnd x t), ← mul_assoc]

end XuGap.ActualNativeSignedPathSeam948
#print axioms XuGap.ActualNativeSignedPathSeam948.spinSeam_sq
#print axioms XuGap.ActualNativeSignedPathSeam948.signedSeam_square
#print axioms XuGap.ActualNativeSignedPathSeam948.signedPathSeam_stokes
