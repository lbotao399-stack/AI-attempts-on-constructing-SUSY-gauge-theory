import ActualOldNativePhysicalWickPrimitiveAlgebra432
import ActualOrderedLiftRouteCore432
import OriginalActualNativeGroupedPathPrice851
import ActualOldNativeFineCenterCore432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
abbrev ActualOldNativeSmoothOffsetChoice432(L:ℕ):=Fin 4→Fin 4→Fin L
abbrev ActualOldNativeSmoothPathChoice432(L:ℕ):=ActualOldNativeSmoothOffsetChoice432 L×FrameOrder
def actualOldNativeSmoothTotalOffset432(L:ℕ)(d:ActualOldNativeSmoothOffsetChoice432 L):LiftVector:=
  fun i=>(∑a:Fin 4,((d a i).val:ℤ))-4*(((L-1)/2:ℕ):ℤ)
def actualOldNativeSmoothPathRoute432(L:ℕ)(p:ActualOldNativeSmoothPathChoice432 L):List Step:=
  actualOrderedLiftRoute p.2 (actualOldNativeSmoothTotalOffset432 L p.1)
def actualOldNativeSmoothColumnScalar432(L:ℕ):ℂ:=
  (((L:ℝ)*Real.sqrt L:ℝ):ℂ)/((L:ℂ)^16*24)
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
def actualOldNativeCutReadPhase432(cut:NativeSite n)(ls:List (Link n)):ℂ:=
  (ls.map (fun e=>if toNativeSite e.1 e.2=cut e.2 then (-1:ℂ) else 1)).prod
def actualOldNativeSmoothColorColumn432(L:ℕ)(hL:0<L)(hn:n=L*m)
    (U:Config n)(cut:NativeSite n)(readMap:Link n→List Read)(a:ℝ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read where
  Path _ _:=ActualOldNativeSmoothPathChoice432 L
  coeff x y p:=
    let route:=actualOldNativeSmoothPathRoute432 L p
    if endSigned x.1 route=fineCenter L hL hn y.1 ∧ x.2=y.2 then
      (actualOldNativeSmoothColumnScalar432 L*actualOldNativeCutReadPhase432 cut (actualRouteReads x.1 route)) •
        (fun c d=>(adjColor (signedTransport U x.1 route) c d:ℂ))
    else 0
  lift _ _ p:=actualOldNativeSmoothTotalOffset432 L p.1
  reads x _ p:=(actualRouteReads x.1 (actualOldNativeSmoothPathRoute432 L p)).flatMap readMap
  weight _ _ p:=Real.exp (a*(actualOldNativeSmoothPathRoute432 L p).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSmoothColorColumn432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCutReadPhase432
