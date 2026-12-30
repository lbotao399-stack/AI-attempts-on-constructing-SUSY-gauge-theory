import OriginalActualNativePermPath948
import OriginalActualNativeSignedPathSeam948
import OriginalActualNativeReversePath948
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
namespace XuGap.OriginalActualNativeCoverSeam948
open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualNativePathEdit948 ActualNativeSignedPathSeam948
noncomputable section
variable {n:ℕ} [NeZero n]

theorem seam_append (x:Site n) (p q:List Step) :
    signedPathSeam x (p++q)=signedPathSeam x p*signedPathSeam (endSigned x p) q := by
  induction p generalizing x with
  | nil => simp [signedPathSeam,endSigned]
  | cons s p ih =>
    simp only [List.cons_append,signedPathSeam,endSigned]
    rw [ih (stepEnd x s),mul_assoc]

theorem seam_cancel (x:Site n) (s:Step) :
    signedSeam x s*signedSeam (stepEnd x s) (reverseStep s)=1 := by
  rcases s with j|j
  · simp only [signedSeam,stepEnd,reverseStep,retreat_advance,spinSeam_sq]
  · simp only [signedSeam,stepEnd,reverseStep,spinSeam_sq]

theorem seam_cancel_path (x:Site n) (p q:List Step) (s:Step) :
    signedPathSeam x (p++s::reverseStep s::q)=signedPathSeam x (p++q) := by
  rw [seam_append,seam_append]
  simp only [signedPathSeam]
  rw [←mul_assoc (signedSeam (endSigned x p) s),seam_cancel,one_mul,cancel_end]

theorem editSeam (x:Site n) {p q:List Step} (e:Edit p q) :
    signedPathSeam x p=signedPathSeam x q := by
  cases e with
  | swap a b s t =>
    rw [seam_append,seam_append]
    simp only [signedPathSeam]
    rw [signed_step_comm (endSigned x a) s t]
    congr 1
    rw [←mul_assoc,signedSeam_square,mul_assoc]
  | cancel a b s=>exact seam_cancel_path x a b s
  | insert a b s=>exact (seam_cancel_path x a b s).symm

theorem chainSeam (x:Site n) {p q:List Step} (t:Chain p q) :
    signedPathSeam x p=signedPathSeam x q := by
  induction t with
  | nil p=>rfl
  | cons e t ih=>exact (editSeam x e).trans ih

theorem paddingSeam (x:Site n) (p:List Step) : signedPathSeam x (padding p)=1 := by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih =>
    rcases s with j|j
    · simp only [padding,signedPathSeam]
      rw [ih,mul_one]
      exact seam_cancel x (.inl j)
    · exact ih x

/-- Seam equality for the genuine lifted routes, with no loss on
nonzero winding. Generated sorting/cancellation supplies the
witness; no extra seam or endpoint hypothesis. -/
theorem sameLiftSeam (x:Site n) (p q:List Step) (h:SameLift p q) :
    signedPathSeam x p=signedPathSeam x q := by
  obtain ⟨t,_⟩:=perm_chain_count _ _ (padding_perm p q h)
  have he:=chainSeam x t
  simpa only [seam_append,paddingSeam,mul_one] using he

end
end XuGap.OriginalActualNativeCoverSeam948
#print axioms XuGap.OriginalActualNativeCoverSeam948.seam_append
#print axioms XuGap.OriginalActualNativeCoverSeam948.editSeam
#print axioms XuGap.OriginalActualNativeCoverSeam948.sameLiftSeam
