import ActualPaperNativeNegativeReplicaCrossingCount432
import ActualOldNativeCenteredForestCoreRebound432

/-! Explicit actual canonical mixed route, composed in the original
axis order. Within-block crossings of each signed axis are counted
from its true current start. The original centered residue has
|r_i|<L, so the complete physical copied active factor count is
bounded by Σ|z_i|+4 before L and period. No physical mapped route
is resorted, no inference from coarse endpoint differences. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaStraight851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualPaperSignedAxisCrossingCount432(L:ℕ)(x:Site n)(j:Fin 4)(d:ℤ):ℕ:=
  if d<0 then (actualPaperNegativeAxisCrossings432 L x j d.natAbs).card
  else (actualPaperPositiveAxisCrossings432 L x j d.natAbs).card

theorem actualPaperSignedMixedAxisCount432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4)(z r:ℤ)(hr:r.natAbs<L):
    actualPaperSignedAxisCrossingCount432 L x j ((L:ℤ)*z-r)≤z.natAbs+1:=by
  unfold actualPaperSignedAxisCrossingCount432
  split
  · exact (actualPaperNegativeAxisCrossingCount432 L hL hn x j _).trans
      (Nat.succ_le_succ (actualPaperMixedAxisLengthDiv432 L hL z r hr))
  · exact actualPaperMixedPositiveAxisCrossingCount432 L hL hn x j z r hr

def actualPaperMixedCanonicalCrossingCount432(L:ℕ)(x:Site n)(r z:LiftVector):ℕ:=
  let d:=registeredMixedDisplacement L r z
  let x1:=endSigned x (axisRoute 0 (d 0))
  let x2:=endSigned x1 (axisRoute 1 (d 1))
  let x3:=endSigned x2 (axisRoute 2 (d 2))
  actualPaperSignedAxisCrossingCount432 L x 0 (d 0)+
    actualPaperSignedAxisCrossingCount432 L x1 1 (d 1)+
    actualPaperSignedAxisCrossingCount432 L x2 2 (d 2)+
    actualPaperSignedAxisCrossingCount432 L x3 3 (d 3)

theorem actualPaperMixedCanonicalCrossingCountBound432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(r z:LiftVector)
    (hr:∀i,(r i).natAbs<L):
    actualPaperMixedCanonicalCrossingCount432 L x r z≤(∑i,(z i).natAbs)+4:=by
  let d:=registeredMixedDisplacement L r z
  let x1:=endSigned x (axisRoute 0 (d 0))
  let x2:=endSigned x1 (axisRoute 1 (d 1))
  let x3:=endSigned x2 (axisRoute 2 (d 2))
  have h0:=actualPaperSignedMixedAxisCount432 L hL hn x 0 (z 0) (r 0) (hr 0)
  have h1:=actualPaperSignedMixedAxisCount432 L hL hn x1 1 (z 1) (r 1) (hr 1)
  have h2:=actualPaperSignedMixedAxisCount432 L hL hn x2 2 (z 2) (r 2) (hr 2)
  have h3:=actualPaperSignedMixedAxisCount432 L hL hn x3 3 (z 3) (r 3) (hr 3)
  change actualPaperSignedAxisCrossingCount432 L x 0 (d 0)+
    actualPaperSignedAxisCrossingCount432 L x1 1 (d 1)+
    actualPaperSignedAxisCrossingCount432 L x2 2 (d 2)+
    actualPaperSignedAxisCrossingCount432 L x3 3 (d 3)≤_
  rw [Fin.sum_univ_four]
  change actualPaperSignedAxisCrossingCount432 L x 0 ((L:ℤ)*z 0-r 0)+
    actualPaperSignedAxisCrossingCount432 L x1 1 ((L:ℤ)*z 1-r 1)+
    actualPaperSignedAxisCrossingCount432 L x2 2 ((L:ℤ)*z 2-r 2)+
    actualPaperSignedAxisCrossingCount432 L x3 3 ((L:ℤ)*z 3-r 3)≤_
  omega

theorem actualPaperPhysicalMixedCanonicalCrossingCountBound432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(z:LiftVector):
    actualPaperMixedCanonicalCrossingCount432 L x
      (actualCenteredMidResidue L (registeredResidue L hL x)) z≤(∑i,(z i).natAbs)+4:=by
  apply actualPaperMixedCanonicalCrossingCountBound432 L hL hn
  intro i
  change (actualOldNativeCenteredOffset432 L x i).natAbs<L
  exact (actualOldNativeOffsetBound432 L hL x i).trans_lt (by omega)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperSignedMixedAxisCount432
#print axioms Step17Source.Occupied.Marked.actualPaperMixedCanonicalCrossingCountBound432
#print axioms Step17Source.Occupied.Marked.actualPaperPhysicalMixedCanonicalCrossingCountBound432
