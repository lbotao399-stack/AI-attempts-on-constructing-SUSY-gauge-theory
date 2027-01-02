import ActualOldNativeAnnularSecondaryReadSet432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
variable {n:ℕ}[NeZero n]

/-- The zero lift in the true finite cut roster includes the
primitive elementary face at the same root, even when R=0. -/
theorem actualOldNativeAnnularPrimaryInSecondaryReads432
    (x:Site n)(R:ℕ)(μ ν:Fin 4)(e:Link n)
    (he:e∈actualRouteReads x (nativeSelectedFaceRoute μ ν)):
    e∈actualOldNativeAnnularSecondaryReadSet432 x R:=by
  let u:Fin 4→Fin (2*R+1):=fun _=>⟨R,by omega⟩
  have hu:boundedLiftVector R u=(fun _=>0):=by
    funext i
    simp [boundedLiftVector,u]
  have hp:canonicalRoute (boundedLiftVector R u)=[]:=by
    rw [hu]
    simp [canonicalRoute,axisRoute]
  apply actualOldNativeAnnularSecondaryReadMem432 x R u μ ν e
  · rw [hp]
    simp
  · rw [hp,List.nil_append]
    exact he
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularPrimaryInSecondaryReads432
