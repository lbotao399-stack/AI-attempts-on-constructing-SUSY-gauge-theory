import ActualOldPhysicalReadClosureCore432
import ActualOldFrameFlatReverseSum432
import ActualFirstRootedBondLinearBound432

/-! Literal native original chosen hard-fine forest path through one
positive stored edge. Retain the two true chosen root routes and actual
negative predecessor on the reverse read. No arbitrary canonical tree.
The active cochain zero on all original forest stored occurrences
implies exact signed tree path integral = that physical fine entry. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

def actualFirstNativeTreeEdgePath432 (F:ActualAuxiliaryForestPaths n)(e:Link n):List Step:=
  (F.route e.1 ++ [.inl e.2]) ++ reverseGaugeRoute (F.route (advance e.1 e.2))

theorem actualFirstNativeForestRouteReadZero432(F:ActualAuxiliaryForestPaths n)
    (A:Cochain n)(x:Site n)(hTree:∀e∈actualRouteReads (F.root x) (F.route x),A e=0):
    sumSigned A (F.root x) (F.route x)=0:=by
  have h:=actualSumSigned_readBound432 A (F.root x) (F.route x) 0 (le_refl _)
    (fun e he=>by simp [hTree e he])
  rw [mul_zero,abs_nonpos_iff] at h
  exact h

theorem actualFirstNativeTreeEdgePathRead432(F:ActualAuxiliaryForestPaths n)
    (A:Cochain n)(hTree:∀x:Site n,∀e∈actualRouteReads (F.root x) (F.route x),A e=0)
    (e:Link n):
    sumSigned A (F.root e.1) (actualFirstNativeTreeEdgePath432 F e)=A e:=by
  unfold actualFirstNativeTreeEdgePath432
  rw [sumSigned_append,endSigned_append,F.endpoint,sumSigned_append,F.endpoint]
  have h1:=actualFirstNativeForestRouteReadZero432 F A e.1 (hTree e.1)
  have h2:=actualFirstNativeForestRouteReadZero432 F A (advance e.1 e.2) (hTree (advance e.1 e.2))
  rw [h1]
  simp only [sumSigned,stepVal,stepEnd,endSigned,add_zero,zero_add]
  have hr:=actualFrameFlatReverseSum432 A (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2))
  rw [F.endpoint] at hr
  rw [hr,h2,neg_zero,add_zero]

theorem actualFirstNativeTreeEdgePathEnd432(F:ActualAuxiliaryForestPaths n)(e:Link n):
    endSigned (F.root e.1) (actualFirstNativeTreeEdgePath432 F e)=F.root (advance e.1 e.2):=by
  unfold actualFirstNativeTreeEdgePath432
  rw [endSigned_append,endSigned_append,F.endpoint]
  simp only [endSigned,stepEnd]
  have hr:=actualGaugeReverseEnd (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2))
  rw [F.endpoint] at hr
  exact hr

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativeTreeEdgePathRead432
#print axioms Step17Source.Occupied.Marked.actualFirstNativeTreeEdgePathEnd432
