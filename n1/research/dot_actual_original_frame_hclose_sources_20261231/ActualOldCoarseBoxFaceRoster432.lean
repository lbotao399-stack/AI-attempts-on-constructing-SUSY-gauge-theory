import ActualOldCoarseBoxParentRadius432
import ActualOldRegisteredBoxColumnPrice432

/-! Actual ordered internal face budget of the one larger
rectangle equals at most twice the true registered positive
physical fine face sum of the same fixed-radius Box. True
physical lower face key, no raw winding shortening or extra
signed-channel multiplication. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualCoarseBoxChord851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaParent851 XuGap.ActualPhysicalRowPriceBinding851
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

theorem actualOldNativePlaquetteGroupSwap432(U:Config N.val)(x:Site N.val)(i j:Fin 4):
    plaquetteGroup U x j i=(plaquetteGroup U x i j)⁻¹:=by
  unfold plaquetteGroup
  group

def ActualOldRectInternalSortedFace432(p:ℕ):Type:=
  {q:ActualStationaryRectPoint432 p×Fin 4×Fin 4//
    q.2.1<q.2.2 ∧ actualOldRectInternalEdge432 p q.1 q.2.1 ∧
      actualOldRectInternalEdge432 p q.1 q.2.2}
noncomputable instance (p:ℕ):Fintype (ActualOldRectInternalSortedFace432 p):=Fintype.ofFinite _

def actualOldRectInternalFaceRead432(root:Site N.val)(p:ℕ)
    (a:ActualOldRectInternalSortedFace432 p):F:=
  (actualOldFramePatchSite432 root p a.val.1,actualOldSortedFacePlane432 a.val.2.1 a.val.2.2 a.property.1)

theorem actualOldRectInternalFaceReadInjective432(root:Site N.val)(p:ℕ)(hpn:p≤N.val):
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

/-- Ordered i,j bank (i≠j) splits into sorted positive and
its reversed bijection. The swapped group loop inverse has
the same chord, so precisely factor two. -/
theorem actualOldRectOrderedFaceSumPositive432(U:Config N.val)(root:Site N.val)(p:ℕ):
    actualOldRectOrderedFaceSum432 U root p=
      2*∑a:ActualOldRectInternalSortedFace432 p,chord (plaquetteGroup U
        (actualOldFramePatchSite432 root p a.val.1) a.val.2.1 a.val.2.2):=by
  classical
  unfold actualOldRectOrderedFaceSum432
  have he:∀i j f,actualOldRectInternalFacePrice432 U root p f i j=
    actualOldRectInternalFacePrice432 U root p f j i:=by
    intro i j f
    unfold actualOldRectInternalFacePrice432
    rw [actualOldNativePlaquetteGroupSwap432,nativeChordInv]
    simp [ne_comm,and_left_comm,and_assoc]
  have hp:∀i j f,actualOldRectInternalFacePrice432 U root p f i j=
    (if i<j∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j then
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f) i j) else 0)+
    (if j<i∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j then
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f) i j) else 0):=by
    intro i j f
    rcases lt_trichotomy i j with h|h|h <;>
      simp [actualOldRectInternalFacePrice432,h,ne_of_lt,ne_of_gt,not_lt_of_ge,And.comm,And.left_comm]
  simp_rw [hp,Finset.sum_add_distrib]
  have hswap:(∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,
    if j<i∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j then
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f) i j) else 0)=
    ∑i:Fin 4,∑j:Fin 4,∑f:ActualStationaryRectPoint432 p,
    if i<j∧actualOldRectInternalEdge432 p f i∧actualOldRectInternalEdge432 p f j then
      chord (plaquetteGroup U (actualOldFramePatchSite432 root p f) i j) else 0:=by
    rw [Finset.sum_comm]
    simp [actualOldNativePlaquetteGroupSwap432,nativeChordInv,and_left_comm,and_assoc]
  rw [hswap,←two_mul]
  congr 1
  simp only [Fintype.sum_subtype,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm]

theorem actualOldRectOrderedFaceBoxBound432
    (X:Input (n:=N.val)(m:=M.val)(F:=F)(B:=RegisteredBond M.val)(C:=C)(K:=RegisteredComplement M.val))
    (hFine:∀q,X.fx q=q.1 ∧ X.fμ q=orderedFaceAxis q.2 0 ∧ X.fν q=orderedFaceAxis q.2 1)
    (L p K:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(hp:p≤K*L)(hpn:p≤N.val)(f:C):
    actualOldRectOrderedFaceSum432 X.U (fineCenter L hL hNM f.1) p≤
      2*∑q∈actualOldRegisteredFineBox432 L (K+2) f,chord (X.fineGroup q):=by
  classical
  let root:=fineCenter L hL hNM f.1
  let e:=actualOldRectInternalFaceRead432 root p
  have hsub:(Finset.univ.image e)⊆actualOldRegisteredFineBox432 L (K+2) f:=by
    intro q hq
    obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,actualOldCoarseBoxParentRadius432 L p K hL hNM hp f.1 a.val.1⟩
  have hread:∀a:ActualOldRectInternalSortedFace432 p,
    chord (plaquetteGroup X.U (actualOldFramePatchSite432 root p a.val.1) a.val.2.1 a.val.2.2)=
      chord (X.fineGroup (e a)):=by
    intro a
    simp [Input.fineGroup,hFine,actualOldRectInternalFaceRead432,e,actualOldSortedFacePlaneAxis432]
  rw [actualOldRectOrderedFaceSumPositive432]
  simp_rw [hread]
  rw [←Finset.sum_image]
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>Real.sqrt_nonneg _)
  · exact fun _ _ _ _ h=>actualOldRectInternalFaceReadInjective432 root p hpn h

end Step17Source.Occupied.Marked
