import OriginalActualNativePermPath948
import OriginalActualNativeSignedPathSeam948

/-! Native AP seam along the actual finite edit program. A same lifted
signed displacement has the same spin factor, even across torus seams.
This is not a statement for equal torus endpoints alone. -/
namespace XuGap.ActualNativeSameLiftSeam851
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
 ActualNativeSignedPathStokes948 ActualNativeSignedPathSeam948
variable {n:ℕ}[NeZero n]

theorem seamAppend (x:Site n)(p q:List Step):signedPathSeam x (p++q)=signedPathSeam x p*signedPathSeam (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>simp [signedPathSeam,endSigned]
  | cons s p ih=>simp only [List.cons_append,signedPathSeam,endSigned,ih]; ring

theorem seamCancelUnit (x:Site n)(s:Step):signedSeam x s*signedSeam (stepEnd x s) (reverseStep s)=1:=by
  rcases s with j|j
  · simp only [signedSeam,stepEnd,reverseStep,retreat_advance]; exact spinSeam_sq x j
  · simp only [signedSeam,stepEnd,reverseStep]; exact spinSeam_sq (retreat x j) j

theorem seamCancelPath (x:Site n)(p q:List Step)(s:Step):
    signedPathSeam x (p++s::reverseStep s::q)=signedPathSeam x (p++q):=by
  rw [seamAppend,seamAppend]
  simp only [signedPathSeam]
  rw [←mul_assoc (signedSeam (endSigned x p) s),seamCancelUnit,one_mul,cancel_end]

theorem seamSwapPath (x:Site n)(p q:List Step)(s t:Step):
    signedPathSeam x (p++s::t::q)=signedPathSeam x (p++t::s::q):=by
  rw [seamAppend,seamAppend]
  simp only [signedPathSeam]
  rw [←mul_assoc (signedSeam (endSigned x p) s),←mul_assoc (signedSeam (endSigned x p) t),
    signedSeam_square,signed_step_comm]

theorem seamEdit (x:Site n){p q:List Step}(e:Edit p q):signedPathSeam x p=signedPathSeam x q:=by
  cases e with
  | swap a b s t=>exact seamSwapPath x a b s t
  | cancel a b s=>exact seamCancelPath x a b s
  | insert a b s=>exact (seamCancelPath x a b s).symm

theorem seamChain (x:Site n){p q:List Step}(t:Chain p q):signedPathSeam x p=signedPathSeam x q:=by
  induction t with
  | nil=>rfl
  | cons e t ih=>exact (seamEdit x e).trans ih

theorem seamPadding (x:Site n)(p:List Step):signedPathSeam x (padding p)=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rcases s with j|j
    · simp only [padding,signedPathSeam]
      rw [ih,mul_one]
      exact seamCancelUnit x (.inl j)
    · exact ih x

theorem sameLiftSeam (x:Site n)(p q:List Step)(hLift:SameLift p q):
    signedPathSeam x p=signedPathSeam x q:=by
  obtain ⟨t,_⟩:=perm_chain_count _ _ (padding_perm p q hLift)
  have h:=seamChain x t
  rw [seamAppend,seamAppend,seamPadding,seamPadding,mul_one,mul_one] at h
  exact h

theorem seamNorm (x:Site n)(p:List Step):‖signedPathSeam x p‖=1:=by
  induction p generalizing x with
  | nil=>simp [signedPathSeam]
  | cons s p ih=>
    simp only [signedPathSeam,norm_mul,ih,mul_one]
    rcases s with j|j
    · change ‖spinSeam x j‖=1
      unfold spinSeam
      split <;> norm_num
    · change ‖spinSeam (retreat x j) j‖=1
      unfold spinSeam
      split <;> norm_num

end XuGap.ActualNativeSameLiftSeam851
#print axioms XuGap.ActualNativeSameLiftSeam851.sameLiftSeam
#print axioms XuGap.ActualNativeSameLiftSeam851.seamNorm
