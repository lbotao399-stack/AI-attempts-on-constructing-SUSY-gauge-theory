import ActualOldNativeAffineSignedWeakGauge432
import ActualOldNativeSignedFineCenter432
import ActualOldNativeAnyNoiseBondWeakBall432

/-! Genuine all-H mapped stored-read ball: all pair/root and every
tagged middle line are physically reached from the original fine
center in ≤5L+12P actual signed steps. The signed affine stored
read map transports this into one original coarse-parent ball about
the signed coarse root with exact positive/negative predecessor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
local notation "H"=>ActualOldNativeAffineChannel432

theorem actualOldNativeAllChannelSignedTaggedReadBall432
    (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (h:H)(e:Link M.val)(P D:ℕ)(hLift:∀x k,|T.lift x k|≤(P:ℤ))
    (hD:((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2≤(D:ℝ))
    {TagB:Type}(member:Link M.val→TagB→I):
    let w:=actualOldFineParentWeakSet432 (N:=N) step.L
      (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) D
    (∀y,(y=e.1∨y=advance e.1 e.2)→∀x z o,∀f∈actualRouteReads
      (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift x)))
      (actualOrderedLiftRoute o (T.lift z-T.lift x)),
        actualOldNativeAffineSignedStored432 h f∈w)∧
    (∀y,(y=e.1∨y=advance e.1 e.2)→∀x o,∀f∈actualRouteReads
      (fineCenter step.L step.hL hNM y) (actualOrderedLiftRoute o (T.lift x)),
        actualOldNativeAffineSignedStored432 h f∈w)∧
    (∀j:TagB,∀f∈actualRouteReads
      (endSigned (fineCenter step.L step.hL hNM e.1) (canonicalRoute (T.lift (member e j))))
      (List.replicate step.L (.inl e.2)),
        actualOldNativeAffineSignedStored432 h f∈w):=by
  dsimp only
  let root:=fineCenter step.L step.hL hNM e.1
  let B:=5*step.L+12*P
  have hC:∀x:I,(canonicalRoute (T.lift x)).length≤4*P:=by
    intro x
    rw [canonicalRoute_length]
    calc
      _≤∑i:Fin 4,P:=Finset.sum_le_sum (fun i _=>by
        have hh:=hLift x i
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _=_:=by simp
  have hP:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤8*P:=by
    intro i j o
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,2*P:=Finset.sum_le_sum (fun k _=>by
        have hi:=abs_le.mp (hLift i k)
        have hj:=abs_le.mp (hLift j k)
        have hh:|(T.lift j-T.lift i) k|≤(2:ℤ)*P:=by
          change |T.lift j k-T.lift i k|≤(2:ℤ)*P
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _=_:=by simp <;> ring
  have hR:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤4*P:=by
    intro i o
    rw [actualOldOrderedLiftRouteLenEq432]
    exact hC i
  have hY:∀y,(y=e.1∨y=advance e.1 e.2)→
      actualOldNativeReach432 root (fineCenter step.L step.hL hNM y) step.L:=by
    intro y hy
    rcases hy with rfl|rfl
    · exact ⟨[],by simp,rfl⟩
    · refine ⟨List.replicate step.L (.inl e.2),by simp,?_⟩
      exact (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM e).rootSpacing
  have hX:∀y,(y=e.1∨y=advance e.1 e.2)→∀x:I,
    actualOldNativeReach432 root (endSigned (fineCenter step.L step.hL hNM y) (canonicalRoute (T.lift x))) (step.L+4*P):=by
    intro y hy x
    exact actualOldNativeReachTrans432 _ _ _ _ _ (hY y hy) ⟨canonicalRoute (T.lift x),hC x,rfl⟩
  have hMap:∀f:Link N.val,actualOldNativeReach432 root f.1 B→
    actualOldNativeAffineSignedStored432 h f∈actualOldFineParentWeakSet432 (N:=N) step.L
      (toNativeSite (actualOldNativeAffineSignedSite432 h e.1)) D:=by
    intro f hr
    have hh:=actualOldNativeSignedStoredParentDist432 step.L step.hL hNM h root f B hr
    rw [show nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h root)=
      toNativeSite (actualOldNativeAffineSignedSite432 h e.1) from
        actualOldNativeSignedFineCenterParent432 step.L step.hL hNM h e.1] at hh
    have hdist:=hh.trans hD
    simp only [actualOldFineParentWeakSet432,Finset.mem_filter,Finset.mem_univ,true_and]
    change (nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
      (nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedStored432 h f).1):ℝ)≤(D:ℝ) at hdist
    exact_mod_cast hdist
  refine ⟨?_,?_,?_⟩
  · intro y hy x z o f hf
    apply hMap
    have hpath:actualOldNativeReach432 _ f.1 (8*P):=
      actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeReadEndpointsReach432 _ _ _ hf).1 (hP x z o)
    exact actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeReachTrans432 _ _ _ _ _ (hX y hy x) hpath) (by dsimp [B];omega)
  · intro y hy x o f hf
    apply hMap
    have hpath:actualOldNativeReach432 _ f.1 (4*P):=
      actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeReadEndpointsReach432 _ _ _ hf).1 (hR x o)
    exact actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeReachTrans432 _ _ _ _ _ (hY y hy) hpath) (by dsimp [B];omega)
  · intro j f hf
    apply hMap
    have hpath:actualOldNativeReach432 _ f.1 step.L:=
      actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeReadEndpointsReach432 _ _ _ hf).1 (by simp)
    exact actualOldNativeReachMonotone432 _ _ _ _ (actualOldNativeReachTrans432 _ _ _ _ _ (hX e.1 (Or.inl rfl) (member e j)) hpath) (by dsimp [B];omega)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelSignedTaggedReadBall432
