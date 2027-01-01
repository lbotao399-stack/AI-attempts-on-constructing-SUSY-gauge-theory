import ActualPaperNativeBasedPairDescriptorRetained432

/-! Same actual sparse model preliminary and straight sample paths.
Preliminary retained occurrences are an actual prefix of a complete
based pair at the same member, hence paid by exact stage count.
Straight L fine steps have at most 2 copied crossings and 1 actual
marked stored occurrence, so retained ≤3. No wrapped shortcut. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualPhysicalFlatSymbolEntry851
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

private theorem actualPaperSimpleNodupMark432 {α:Type}[DecidableEq α]
    (l:List α)(e:α)(hl:l.Nodup):l.countP (fun f=>decide (f=e))≤1:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    obtain ⟨hna,hn⟩:=List.nodup_cons.mp hl
    by_cases h:a=e
    · subst a
      have hz:l.countP (fun f=>decide (f=e))=0:=by
        rw [List.countP_eq_zero]
        intro f hf
        simpa using (fun he:f=e=>hna (he ▸ hf))
      simp [hz]
    · simpa [h] using ih hn

theorem actualPaperNativeStraightRetained432(L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4)(e:Link n):
    (rawTopNativeCopiedFineMarkDescriptors432 L e (rawTopNativePathDescriptors432 x (List.replicate L (.inl j)))).length≤3:=by
  have hLn:L≤n:=by rw [hn];exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hp:axisRoute j (L:ℤ)=List.replicate L (.inl j):=by simp [axisRoute]
  have hCount:=actualPaperSignedAxisCountGeneral432 L hL hn x j (L:ℤ)
  rw [←actualPaperReplicaAxisReadCount432 L x j (L:ℤ),hp] at hCount
  unfold actualPaperReplicaPathCrossingReads432 at hCount
  have hC:(actualRouteReads x (List.replicate L (.inl j))).countP (fun l=>decide (crosses L l.1 l.2))≤2:=by
    simpa [Nat.div_self hL] using hCount
  have hN:(actualRouteReads x (List.replicate L (.inl j))).Nodup:=by
    rw [←hp]
    exact actualPaperAxisStoredReadNodup432 x j (L:ℤ) (by simpa using hLn)
  have hE:=actualPaperSimpleNodupMark432 _ e hN
  exact (rawTopNativeCopiedFineMarkReadLength432 L e x (List.replicate L (.inl j))).trans ((Nat.add_le_add hC hE).trans (by omega))

theorem actualPaperNativePreliminaryRetainedStage432(L J:ℕ)(hL:0<L)(hn:n=L*m)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (hLift:∀i j,|lift i j|≤((J+3)*L:ℕ))(hSize:2*((J+3)*L)≤n)(e:Link n)(i:I):
    (rawTopNativeCopiedFineMarkDescriptors432 L e (rawTopNativePathDescriptors432 r (actualOrderedLiftRoute σ (lift i)))).length≤16*(J+3)+15:=by
  have h:=actualPaperActualBasedPairDescriptorRetainedStage432 L J hL hn r lift σ hLift hSize e i i σ
  unfold rawTopNativeBasedPairDescriptors432 rawTopNativeCopiedFineMarkDescriptors432 at h
  simp only [List.filter_append,List.length_append] at h
  change (rawTopNativeCopiedFineMarkDescriptors432 L e (rawTopNativePathDescriptors432 r (actualOrderedLiftRoute σ (lift i)))).length≤_
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperNativeStraightRetained432
#print axioms Step17Source.Occupied.Marked.actualPaperNativePreliminaryRetainedStage432
