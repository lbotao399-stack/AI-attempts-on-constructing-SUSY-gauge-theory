import OriginalActualNativePathEdit948
import OriginalActualNativeSignedPathSeam948

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
namespace XuGap.ActualNativePathEdit948
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeSignedPathStokes948 ActualNativeSignedPathSeam948
noncomputable section
variable {n : ℕ} [NeZero n]

/-- The actual reversed physical path, each reverse step reading the
preceding original stored link. -/
def reversePath (p : List Step) : List Step := p.reverse.map reverseStep

theorem reverse_stepUnit (U : Config n) (x : Site n) (s : Step) :
    stepUnit U (stepEnd x s) (reverseStep s) = (stepUnit U x s)⁻¹ := by
  rcases s with j|j
  · simp [stepUnit,stepEnd,reverseStep,retreat_advance]
  · simp [stepUnit,stepEnd,reverseStep]

theorem reversePath_cons (s : Step) (p : List Step) :
    reversePath (s::p)=reversePath p++[reverseStep s] := by
  simp [reversePath,List.reverse_cons,List.map_append]

theorem reverse_end (x : Site n) (p : List Step) :
    endSigned (endSigned x p) (reversePath p)=x := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    simp only [endSigned,reversePath_cons,endSigned_append,ih]
    exact cancel_end x s

theorem reverse_transport (U : Config n) (x : Site n) (p : List Step) :
    signedTransport U (endSigned x p) (reversePath p)=(signedTransport U x p)⁻¹ := by
  induction p generalizing x with
  | nil => simp [reversePath,signedTransport,endSigned]
  | cons s p ih =>
    simp only [endSigned,reversePath_cons,signedTransport_append,ih,reverse_end]
    simp only [signedTransport,mul_one,reverse_stepUnit,mul_inv_rev]

theorem signedPathSeam_append (x : Site n) (p q : List Step) :
    signedPathSeam x (p++q)=signedPathSeam x p*signedPathSeam (endSigned x p) q := by
  induction p generalizing x with
  | nil => simp [signedPathSeam,endSigned]
  | cons s p ih =>
    simp only [List.cons_append,signedPathSeam,endSigned]
    rw [ih (stepEnd x s),mul_assoc]

theorem reverse_stepSeam (x : Site n) (s : Step) :
    signedSeam (stepEnd x s) (reverseStep s)=signedSeam x s := by
  rcases s with j|j
  · simp [signedSeam,stepEnd,reverseStep,retreat_advance]
  · rfl

theorem reverse_seam (x : Site n) (p : List Step) :
    signedPathSeam (endSigned x p) (reversePath p)=signedPathSeam x p := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    simp only [endSigned,reversePath_cons,signedPathSeam_append,ih,reverse_end]
    simp [signedPathSeam,reverse_stepSeam,mul_comm]

end
end XuGap.ActualNativePathEdit948
#print axioms XuGap.ActualNativePathEdit948.reverse_end
#print axioms XuGap.ActualNativePathEdit948.reverse_transport
#print axioms XuGap.ActualNativePathEdit948.reverse_seam
