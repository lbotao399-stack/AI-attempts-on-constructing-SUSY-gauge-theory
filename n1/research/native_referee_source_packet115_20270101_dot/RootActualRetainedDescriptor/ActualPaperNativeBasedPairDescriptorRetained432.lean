import ActualPaperNativeBasedPairExternalCrossingCount432
import Step05ActualNativeCopiedFineMarkBasedPairCount432

/-! Actual complete based descriptor retained count, not a free
path-length callback. Combines exact original three-path external
crossing count, same true fine occurrence multiplicity, and exact
native descriptor projection. Before-L cap for any physical base
under original nonwrapping lift size. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualReplicaParent851 XuGap.ActualPhysicalFlatSymbolEntry851
variable {n m:ℕ}[NeZero n][NeZero m]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualPaperActualBasedPairDescriptorRetained432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(P:ℕ)
    (hLift:∀i j,|lift i j|≤(P:ℤ))(hSize:2*P≤n)(e:Link n)(x u:I)(o:FrameOrder):
    (rawTopNativeCopiedFineMarkDescriptors432 L e
      (rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) x u o)).length≤(16*P)/L+15:=by
  have hx:∀j,(lift x j).natAbs≤n:=by
    intro j
    have h:=hLift x j
    rw [←Int.natCast_natAbs] at h
    have hh:(lift x j).natAbs≤P:=by exact_mod_cast h
    omega
  have hu:∀j,(lift u j).natAbs≤n:=by
    intro j
    have h:=hLift u j
    rw [←Int.natCast_natAbs] at h
    have hh:(lift u j).natAbs≤P:=by exact_mod_cast h
    omega
  have hp:∀j,((lift u-lift x) j).natAbs≤n:=by
    intro j
    have h:|(lift u-lift x) j|≤(2:ℤ)*P:=by
      change |lift u j-lift x j|≤_
      have hx:=abs_le.mp (hLift x j)
      have hu:=abs_le.mp (hLift u j)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [←Int.natCast_natAbs] at h
    have hh:((lift u-lift x) j).natAbs≤2*P:=by exact_mod_cast h
    exact hh.trans hSize
  let W:=actualOrderedFrameTable r lift σ
  have hC:(rawTopNativeBasedPairStoredReads432 W x u o).countP (fun f=>decide (crosses L f.1 f.2))≤(16*P)/L+12:=
    actualPaperActualBasedPairExternalBeforeL432 L hL hn r lift σ x u o P hLift
  have hE:(rawTopNativeBasedPairStoredReads432 W x u o).countP (fun f=>decide (f=e))≤3:=
    actualPaperActualBasedPairFineMarkMultiplicity432 r lift σ x u o hx hu hp e
  exact (rawTopNativeBasedPairCopiedFineMarkCount432 W x u o L e _ hC hE).trans (by omega)

theorem actualPaperActualBasedPairDescriptorRetainedStage432
    (L J:ℕ)(hL:0<L)(hn:n=L*m)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)
    (hLift:∀i j,|lift i j|≤((J+3)*L:ℕ))(hSize:2*((J+3)*L)≤n)(e:Link n)(x u:I)(o:FrameOrder):
    (rawTopNativeCopiedFineMarkDescriptors432 L e
      (rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) x u o)).length≤16*(J+3)+15:=by
  have h:=actualPaperActualBasedPairDescriptorRetained432 L hL hn r lift σ ((J+3)*L) hLift hSize e x u o
  rw [←Nat.mul_assoc,Nat.mul_div_cancel _ hL] at h
  exact h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperActualBasedPairDescriptorRetained432

#print axioms Step17Source.Occupied.Marked.actualPaperActualBasedPairDescriptorRetainedStage432
