import ActualOldNativeSharedRootGradientFamily432
import ActualOldNativeStraightMode432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948
open scoped BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeReplicatePositiveSum432(A:Cochain N.val)(x:Site N.val)(i:Fin 4)(n:ℕ):
    sumSigned A x (List.replicate n (.inl i))=
      ∑b:Fin n,A (endSigned x (List.replicate b.val (.inl i)),i):=by
  induction n generalizing x with
  | zero=>simp [sumSigned]
  | succ n ih=>
    rw [List.replicate_succ,sumSigned,Fin.sum_univ_succ]
    simp only [stepVal,stepEnd,Fin.val_zero,List.replicate_zero,endSigned,Fin.val_succ]
    rw [ih]
    simp only [List.replicate_succ,endSigned,stepEnd]
theorem actualOldNativeReplicateAfterOffset432(x:Site N.val)(z:LiftVector)(i:Fin 4)(j:ℕ):
    endSigned (endSigned x (canonicalRoute z)) (List.replicate j (.inl i))=
      endSigned x (canonicalRoute (z+Pi.single i (j:ℤ))):=by
  rw [←endSigned_append]
  apply actualSameLiftEnd
  intro μ
  have hh:signedNet (canonicalRoute z++List.replicate j (.inl i)) μ=
    signedNet (canonicalRoute (z+Pi.single i (j:ℤ))) μ:=by
    rw [canonicalRoute_net]
    unfold signedNet
    simp only [List.count_append,List.count_replicate]
    have h:=canonicalRoute_net z μ
    unfold signedNet at h
    by_cases hμ:i=μ
    · subst μ
      simp [Pi.add_apply] at *
      omega
    · have hμ':μ≠i:=Ne.symm hμ
      simp [Pi.add_apply,Pi.single_eq_of_ne hμ',hμ,hμ'] at *
      omega
  unfold signedNet at hh
  omega
theorem actualOldNativeRecordStraightRebind432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (G:ActualOldSharedRootRecords432 (I:=I) (J:=step.J) step.hL hNM)
    (A:Site N.val→Fin 4×Fin 3→ℝ)(y:Site M.val)(i:Fin 4)(c:Fin 3):
    (actualOldNativeRecordStraight432 (G.D y i) (fun q=>A q.1 (q.2,c)):ℂ)=
      actualOldNativeStraightLinear432 step hNM (fun x q=>(A x q:ℂ)) y i c:=by
  unfold actualOldNativeRecordStraight432 actualOldNativeStraightLinear432
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  rw [actualOldNativeReplicatePositiveSum432]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  unfold actualFirstRecordLeftSite432
  rw [(G.D y i).memberLift d,G.left y i,G.axis y i,actualOldNativeReplicateAfterOffset432]
  rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRecordStraightRebind432
