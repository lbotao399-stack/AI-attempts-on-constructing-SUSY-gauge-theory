import OriginalActualReplicaStraightRebound851
import ActualPaperReplicaAxisCountArithmetic432

/-! Actual before-L crossing multiplicity of a monotone native fine
axis block. It uses the actual centered replica crossing predicate,
including the fine periodic seam (also when coarse M=1). Constant
interior factors are not counted. For original mixed displacement
L z-r, |r|<L yields at most |z|+1 copied coarse factors. The negative
axis is read by reversed lower endpoints of the same positive segment;
the full actual canonical word rebind remains separate. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaStraight851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualPaperPositiveAxisCrossings432(L:ℕ)(x:Site n)(j:Fin 4)(a:ℕ):Finset ℕ:=by
  classical
  exact (Finset.range a).filter (fun k=>crosses L (straightEnd x j k) j)

theorem actualPaperPositiveAxisCrossingCount432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4)(a:ℕ):
    (actualPaperPositiveAxisCrossings432 L x j a).card≤a/L+1:=by
  classical
  have he:actualPaperPositiveAxisCrossings432 L x j a=
      (Finset.range a).filter (fun k=>L∣((coord x j).val+(L-1)/2)+k+1):=by
    ext k
    simp [actualPaperPositiveAxisCrossings432,straightCross L hn]
  rw [he]
  exact Paper.actualPaperCongruenceIndicesCount432 L a _ hL

theorem actualPaperMixedAxisLengthDiv432(L:ℕ)(hL:0<L)(z r:ℤ)(hr:r.natAbs<L):
    ((L:ℤ)*z-r).natAbs/L≤z.natAbs:=
  Paper.actualPaperMixedAxisLengthDivArithmetic432 L hL z r hr

theorem actualPaperMixedPositiveAxisCrossingCount432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4)(z r:ℤ)(hr:r.natAbs<L):
    (actualPaperPositiveAxisCrossings432 L x j ((L:ℤ)*z-r).natAbs).card≤z.natAbs+1:=
  (actualPaperPositiveAxisCrossingCount432 L hL hn x j _).trans
    (Nat.succ_le_succ (actualPaperMixedAxisLengthDiv432 L hL z r hr))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperPositiveAxisCrossingCount432
#print axioms Step17Source.Occupied.Marked.actualPaperMixedAxisLengthDiv432
#print axioms Step17Source.Occupied.Marked.actualPaperMixedPositiveAxisCrossingCount432
