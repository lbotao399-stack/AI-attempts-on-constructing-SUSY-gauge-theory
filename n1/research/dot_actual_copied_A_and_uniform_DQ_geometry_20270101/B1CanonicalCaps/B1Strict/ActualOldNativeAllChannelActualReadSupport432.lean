import ActualOldNativeAllChannelDFAbsolute432

/-! Exact all-signed-channel pulled physical reads for the same
original DF and protected DQ. Outside the real stored path roster
every color summand vanishes, without a guessed finite support. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851 XuGap.ActualReplicaPlaquette851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (V:Config M.val)(h:ActualOldNativeAffineChannel432)

theorem actualOldNativeAllChannelPhysicalDFOutside432(f:RegisteredFace N.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
    (hq:actualOldNativeAffineSignedStoredInv432 h q.1∉actualOldOrdinaryFacePotential432 f):
    actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q=0:=by
  unfold actualOldNativeAllChannelPhysicalDF432 actualOldNativeAffinePhysicalColumn432
  dsimp only
  apply Finset.sum_eq_zero
  intro d _
  rw [show actualNativeCurvatureJet (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h)
    f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) (actualOldNativeAffineSignedStoredInv432 h q.1) d c=0 from
    actualOldNativeFinePhysicalReadOutside432 N _ f (actualOldNativeAffineSignedStoredInv432 h q.1,d) c hq,mul_zero]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualOldNativeAffineChannel432→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))

theorem actualOldNativeAllChannelPhysicalDQOutside432(e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
    (hq:let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e
      actualOldNativeAffineSignedStoredInv432 h q.1∉
      actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis):
    actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q=0:=by
  unfold actualOldNativeAllChannelPhysicalDQ432 actualOldNativeAffinePhysicalColumn432
  dsimp only
  apply Finset.sum_eq_zero
  intro d _
  rw [show actualOldDirectReferenceDQValue432 N
      (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h)
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e) c
          (actualOldNativeAffineSignedStoredInv432 h q.1,d)=0 from
      actualOldDirectDQCompleteReadOutside432 N _ _ (actualOldNativeAffineSignedStoredInv432 h q.1,d) c hq,mul_zero]

theorem actualOldNativeAllChannelPhysicalDQAbsFromSameSource432(e:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N)
    (B:ℝ)(hB:0≤B)
    (hD:∀j:ActualOldDirectCol432 N,
      |actualOldDirectReferenceDQValue432 N
        (actualOldNativeAffineSignedField432 (centeredReplica (n:=N.val) step.L V) h)
        (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e) c j|≤B):
    |actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q|≤3*B:=
  actualOldNativeSignedPullAbs432 _ h _ B hB hD q

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelPhysicalDFOutside432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelPhysicalDQOutside432
