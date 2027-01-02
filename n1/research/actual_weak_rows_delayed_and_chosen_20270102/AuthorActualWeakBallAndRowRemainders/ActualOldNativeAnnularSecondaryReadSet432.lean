import ActualOldNativeAnnularPhysicalFineTaylor432
import OriginalActualPhysicalFlatSymbolEntry851
import ActualOldNativeWeakPhysicalGeometry432
/-! Complete literal original fine secondary row physical read
support: every retained lifted Fourier path followed by each
possible terminal elementary face. The set is a read support only;
path multiplicity and all zero/hit selectors remain in actual ell.
Every read tail is within R+4 fine steps of the given anchor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeAnnularRouteReadAppend432
    (x:XuGap.ActualFiniteSU2OverlapU01.Site n)(p q:List Step):
    actualRouteReads x (p++q)=actualRouteReads x p++actualRouteReads (endSigned x p) q:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [List.cons_append,actualRouteReads,endSigned]
    rw [ih]

def actualOldNativeAnnularSecondaryReadSet432
    (x:XuGap.ActualFiniteSU2OverlapU01.Site n)(R:ℕ):Finset (Link n):=by
  classical
  exact Finset.univ.biUnion (fun u:Fin 4→Fin (2*R+1)=>
    let p:=canonicalRoute (boundedLiftVector R u)
    if p.length≤R then Finset.univ.biUnion (fun a:Fin 4×Fin 4=>
      (actualRouteReads x (p++nativeSelectedFaceRoute a.1 a.2)).toFinset)
    else ∅)

theorem actualOldNativeAnnularSecondaryReadMem432
    (x:XuGap.ActualFiniteSU2OverlapU01.Site n)(R:ℕ)(u:Fin 4→Fin (2*R+1))
    (μ ν:Fin 4)(e:Link n)
    (hp:(canonicalRoute (boundedLiftVector R u)).length≤R)
    (he:e∈actualRouteReads x (canonicalRoute (boundedLiftVector R u)++nativeSelectedFaceRoute μ ν)):
    e∈actualOldNativeAnnularSecondaryReadSet432 x R:=by
  classical
  unfold actualOldNativeAnnularSecondaryReadSet432
  apply Finset.mem_biUnion.mpr
  refine ⟨u,Finset.mem_univ _,?_⟩
  rw [if_pos hp]
  exact Finset.mem_biUnion.mpr ⟨(μ,ν),Finset.mem_univ _,List.mem_toFinset.mpr he⟩

theorem actualOldNativeAnnularSecondaryReadRadius432
    (x:XuGap.ActualFiniteSU2OverlapU01.Site n)(R:ℕ)(e:Link n)
    (he:e∈actualOldNativeAnnularSecondaryReadSet432 x R):
    nativeSupDist (toNativeSite x) (toNativeSite e.1)≤R+4:=by
  classical
  unfold actualOldNativeAnnularSecondaryReadSet432 at he
  obtain ⟨u,_,hu⟩:=Finset.mem_biUnion.mp he
  dsimp only at hu
  split_ifs at hu with h
  · obtain ⟨a,_,ha⟩:=Finset.mem_biUnion.mp hu
    have hrad:=actualOldNativeWeakReadRadius432 x
      (canonicalRoute (boundedLiftVector R u)++nativeSelectedFaceRoute a.1 a.2) e
      (List.mem_toFinset.mp ha)
    exact hrad.trans (by simp only [List.length_append,nativeSelectedFaceRoute,List.length_cons,List.length_nil];omega)
  · simp at hu
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRouteReadAppend432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSecondaryReadMem432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSecondaryReadRadius432
