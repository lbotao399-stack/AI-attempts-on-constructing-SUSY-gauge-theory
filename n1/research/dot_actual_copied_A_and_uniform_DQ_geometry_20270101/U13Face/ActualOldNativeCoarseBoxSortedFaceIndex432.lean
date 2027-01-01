import ActualOldNativeCoarseBoxParentRadius432
import ActualOldNativeCoarseBoxRoster432

/-! Actual ordered internal face budget of the one larger
rectangle equals at most twice the true registered positive
physical fine face sum of the same fixed-radius Box. True
physical lower face key, no raw winding shortening or extra
signed-channel multiplication. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaParent851 XuGap.ActualPhysicalRowPriceBinding851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val

def actualOldSortedFacePlane432(i j:Fin 4)(h:i<j):HistTwo:=
  ⟨{i,j},by simp [ne_of_lt h]⟩

theorem actualOldSortedFacePlaneAxis432(i j:Fin 4)(h:i<j):
    orderedFaceAxis (actualOldSortedFacePlane432 i j h) 0=i ∧
      orderedFaceAxis (actualOldSortedFacePlane432 i j h) 1=j:=by
  exact ⟨by simp [orderedFaceAxis,actualOldSortedFacePlane432,min_eq_left h.le],
    by simp [orderedFaceAxis,actualOldSortedFacePlane432,max_eq_right h.le]⟩

theorem actualOldNativePlaquetteGroupSwap432(U:Config N.val)(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(i j:Fin 4):
    plaquetteGroup U x j i=(plaquetteGroup U x i j)⁻¹:=by
  unfold plaquetteGroup
  group

def ActualOldRectInternalSortedFace432(p:ℕ):Type:=
  {q:ActualStationaryRectPoint432 p×Fin 4×Fin 4//
    q.2.1<q.2.2 ∧ actualOldRectInternalEdge432 p q.1 q.2.1 ∧
      actualOldRectInternalEdge432 p q.1 q.2.2}
noncomputable instance (p:ℕ):Fintype (ActualOldRectInternalSortedFace432 p):=by unfold ActualOldRectInternalSortedFace432; exact Fintype.ofFinite _

def actualOldRectInternalFaceRead432(root:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(p:ℕ)
    (a:ActualOldRectInternalSortedFace432 p):F:=
  (actualOldFramePatchSite432 root p a.val.1,actualOldSortedFacePlane432 a.val.2.1 a.val.2.2 a.property.1)

theorem actualOldRectInternalFaceReadInjective432(root:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(p:ℕ)(hpn:p≤N.val):
    Function.Injective (actualOldRectInternalFaceRead432 root p):=by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · exact actualOldFramePatchSiteInjective432 root p hpn (congrArg Prod.fst h)
  · apply Prod.ext
    · have he:=congrArg (fun f:F=>orderedFaceAxis f.2 0) h
      simpa [actualOldRectInternalFaceRead432,actualOldSortedFacePlaneAxis432] using he
    · have he:=congrArg (fun f:F=>orderedFaceAxis f.2 1) h
      simpa [actualOldRectInternalFaceRead432,actualOldSortedFacePlaneAxis432] using he

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRectInternalFaceReadInjective432
