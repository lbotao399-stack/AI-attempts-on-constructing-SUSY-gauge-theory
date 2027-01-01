import ActualPaperNativeBasedPairFineMarkMultiplicity432

/-! Actual complete based-pair external copied read count. Three
literal original path pieces, reverse preliminary retains all
crossing occurrences by exact original reverse stored-read list.
The count is bounded by total ordered length/L+12, independently
of L for P proportional to L. The independent fine strike is not
included here: separately its original occurrence multiplicity ≤3. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaParent851
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualPaperActualBasedPairExternalCrossingCount432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder):
    let W:=actualOrderedFrameTable r lift σ
    ((actualRouteReads W.root (W.preliminary x))++
      (actualRouteReads (W.site x) (W.pair x u o))++
      (actualRouteReads (endSigned W.root (W.preliminary u)) (reverseGaugeRoute (W.preliminary u)))).countP
      (fun e=>decide (crosses L e.1 e.2))≤
      ((W.preliminary x).length+(W.pair x u o).length+(W.preliminary u).length)/L+12:=by
  classical
  intro W
  change ((actualRouteReads r (actualOrderedLiftRoute σ (lift x)))++
    (actualRouteReads (W.site x) (actualOrderedLiftRoute o (lift u-lift x)))++
    (actualRouteReads (endSigned r (actualOrderedLiftRoute σ (lift u)))
      (reverseGaugeRoute (actualOrderedLiftRoute σ (lift u))))).countP
      (fun e=>decide (crosses L e.1 e.2))≤
    ((actualOrderedLiftRoute σ (lift x)).length+(actualOrderedLiftRoute o (lift u-lift x)).length+
      (actualOrderedLiftRoute σ (lift u)).length)/L+12
  rw [actualOldFrameReverseRouteReadList432]
  simp only [List.countP_append,List.countP_reverse]
  have h1:=actualPaperOrderedReplicaCrossingCount432 L hL hn r σ (lift x)
  have h2:=actualPaperOrderedReplicaCrossingCount432 L hL hn (W.site x) o (lift u-lift x)
  have h3:=actualPaperOrderedReplicaCrossingCount432 L hL hn r σ (lift u)
  unfold actualPaperReplicaPathCrossingReads432 at h1 h2 h3
  have hdiv1:=Nat.add_div_le_add_div (actualOrderedLiftRoute σ (lift x)).length
    (actualOrderedLiftRoute o (lift u-lift x)).length L
  have hdiv2:=Nat.add_div_le_add_div ((actualOrderedLiftRoute σ (lift x)).length+
    (actualOrderedLiftRoute o (lift u-lift x)).length) (actualOrderedLiftRoute σ (lift u)).length L
  omega

private theorem actualPaperOrderedLenCanonical432(σ:FrameOrder)(z:LiftVector):
    (actualOrderedLiftRoute σ z).length=(canonicalRoute z).length:=by
  rw [canonicalRoute_length]
  calc
    _=∑k:Fin 4,(z (σ k)).natAbs:=by
      simp [actualOrderedLiftRoute,axisRoute,Fin.sum_univ_four,add_assoc]
    _=_:=Equiv.sum_comp σ (fun k:Fin 4=>(z k).natAbs)

theorem actualPaperActualBasedPairExternalBeforeL432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder)(P:ℕ)
    (hLift:∀i j,|lift i j|≤(P:ℤ)):
    let W:=actualOrderedFrameTable r lift σ
    ((actualRouteReads W.root (W.preliminary x))++
      (actualRouteReads (W.site x) (W.pair x u o))++
      (actualRouteReads (endSigned W.root (W.preliminary u)) (reverseGaugeRoute (W.preliminary u)))).countP
      (fun e=>decide (crosses L e.1 e.2))≤(16*P)/L+12:=by
  intro W
  refine (actualPaperActualBasedPairExternalCrossingCount432 L hL hn r lift σ x u o).trans ?_
  have hOne(i:I)(s:FrameOrder):(actualOrderedLiftRoute s (lift i)).length≤4*P:=by
    rw [actualPaperOrderedLenCanonical432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,P:=Finset.sum_le_sum (fun k _=>by
        have hh:=hLift i k
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _=_:=by simp <;> ring
  have hPair:(actualOrderedLiftRoute o (lift u-lift x)).length≤8*P:=by
    rw [actualPaperOrderedLenCanonical432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,2*P:=Finset.sum_le_sum (fun k _=>by
        have hi:=abs_le.mp (hLift x k)
        have hj:=abs_le.mp (hLift u k)
        have hh:|(lift u-lift x) k|≤(2:ℤ)*P:=by
          change |lift u k-lift x k|≤_
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _=_:=by simp <;> ring
  apply Nat.add_le_add_right
  apply Nat.div_le_div_right
  change (actualOrderedLiftRoute σ (lift x)).length+(actualOrderedLiftRoute o (lift u-lift x)).length+
    (actualOrderedLiftRoute σ (lift u)).length≤16*P
  have hx:=hOne x σ
  have hu:=hOne u σ
  omega

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperActualBasedPairExternalCrossingCount432
#print axioms Step17Source.Occupied.Marked.actualPaperActualBasedPairExternalBeforeL432
