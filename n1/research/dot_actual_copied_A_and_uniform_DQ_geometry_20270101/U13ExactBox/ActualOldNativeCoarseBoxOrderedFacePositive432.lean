import OriginalActualRepairPathCompatibility851
import ActualOldNativeCoarseBoxSortedFaceIndex432
import ActualOldNativeAxialAverageChord432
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
open XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualRepairPathCompatibility851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldRectOrderedFaceSumPositive432(U:Config N.val)(root:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(p:ℕ):
    actualOldRectOrderedFaceSum432 U root p=
      2*∑a:ActualOldRectInternalSortedFace432 p,chord (plaquetteGroup U
        (actualOldFramePatchSite432 root p a.val.1) a.val.2.1 a.val.2.2):=by
  classical
  unfold actualOldRectOrderedFaceSum432
  have hp:∀i j f,actualOldRectInternalFacePrice432 U root p f i j=
    (if i < j ∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j then
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f) i j) else 0)+
    (if j < i ∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j then
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f) i j) else 0):=by
    intro i j f
    rcases lt_trichotomy i j with h|h|h
    · have hn:¬ (j < i):=not_lt_of_ge h.le
      simp [actualOldRectInternalFacePrice432,h,ne_of_lt h,hn]
    · subst j;simp [actualOldRectInternalFacePrice432]
    · have hn:¬ (i < j):=not_lt_of_ge h.le
      simp [actualOldRectInternalFacePrice432,h,ne_of_gt h,hn]
  simp_rw [hp,Finset.sum_add_distrib]
  have hswap:(∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,
    if j < i ∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j then
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f) i j) else 0)=
    ∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,
    if i < j ∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j then
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f) i j) else 0:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    apply Finset.sum_congr rfl;intro f _
    have hcond:(i < j ∧actualOldRectInternalEdge432 p f j∧actualOldRectInternalEdge432 p f i)↔
      (i < j ∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j):=by tauto
    by_cases h:i < j ∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j
    · rw [if_pos (hcond.mpr h),if_pos h,actualOldNativePlaquetteGroupSwap432 U (actualOldFramePatchSite432 root p f) i j,chordInv]
    · rw [if_neg (fun h'=>h (hcond.mp h')),if_neg h]
  rw [hswap,←two_mul]
  congr 1
  let Q:=ActualStationaryRectPoint432 p×Fin 4×Fin 4
  let P:=fun q:Q=>q.2.1<q.2.2 ∧ actualOldRectInternalEdge432 p q.1 q.2.1 ∧ actualOldRectInternalEdge432 p q.1 q.2.2
  let F:=fun q:Q=>chord (plaquetteGroup U (actualOldFramePatchSite432 root p q.1) q.2.1 q.2.2)
  let H:=fun q:Q=>if P q then F q else 0
  change (∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,H (f,i,j))=∑q:ActualOldRectInternalSortedFace432 p,F q.val
  calc
    _=∑i:Fin 4,∑f:ActualStationaryRectPoint432 p,∑j:Fin 4,H (f,i,j):=Finset.sum_congr rfl (fun _ _=>Finset.sum_comm)
    _=∑f:ActualStationaryRectPoint432 p,∑i:Fin 4,∑j:Fin 4,H (f,i,j):=Finset.sum_comm
    _=∑f:ActualStationaryRectPoint432 p,∑ij:Fin 4×Fin 4,H (f,ij.1,ij.2):=Finset.sum_congr rfl (fun f _=>(Fintype.sum_prod_type (fun ij:Fin 4×Fin 4=>H (f,ij.1,ij.2))).symm)
    _=∑q:Q,H q:=(Fintype.sum_prod_type H).symm
    _=_:=by
      change (∑q:Q,if P q then F q else 0)=_
      rw [←Finset.sum_filter]
      have hEq:(Finset.univ:Finset (ActualOldRectInternalSortedFace432 p))=(Finset.univ:Finset Q).subtype P:=by
        ext q;constructor
        · intro _;exact Finset.mem_subtype.mpr (Finset.mem_univ _)
        · intro _;exact Finset.mem_univ _
      rw [hEq]
      exact (Finset.sum_subtype_eq_sum_filter (s:=(Finset.univ:Finset Q)) F (p:=P)).symm


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRectOrderedFaceSumPositive432
