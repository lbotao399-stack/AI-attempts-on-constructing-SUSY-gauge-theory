import Step05ActualNativeActualFinePriorZeroExtendLimits432
import Step05ActualNativeSignedAveragedTensor432
import Step05ActualNativeOriginalA0RootAggregateLimit432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Topology
open Filter
variable {N M:ℕ+}
local instance rootLiftCellN:NeZero N.val:=⟨N.ne_zero⟩
local instance rootLiftCellM:NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldFineCenteredParentLift432(L:ℕ)(hL:0<L)
    (hN:N.val=L*M.val)(x:Site N.val)(i:Fin 4):
    ∃d:ℤ,((coord x i).val:ℤ)=
      (L:ℤ)*((nativeCenteredParent (m:=M.val) L x i).val:ℤ)+
      actualCenteredMidResidue L (registeredResidue L hL x) i+(N.val:ℤ)*d:=by
  let b:ℕ:=(coord x i).val+(L-1)/2
  let q:ℕ:=b/L
  have hb:b%L+L*q=b:=Nat.mod_add_div b L
  have hq:q%M.val+M.val*(q/M.val)=q:=Nat.mod_add_div q M.val
  refine ⟨((q/M.val:ℕ):ℤ),?_⟩
  rw [nativeCenteredParentVal]
  unfold actualCenteredMidResidue registeredResidue
  change ((coord x i).val:ℤ)=
    (L:ℤ)*((q%M.val:ℕ):ℤ)+(((b%L:ℕ):ℤ)-(((L-1)/2:ℕ):ℤ))+
      (N.val:ℤ)*((q/M.val:ℕ):ℤ)
  have hbZ:((b%L:ℕ):ℤ)+(L:ℤ)*(q:ℤ)=(b:ℤ):=by exact_mod_cast hb
  have hqZ:((q%M.val:ℕ):ℤ)+(M.val:ℤ)*((q/M.val:ℕ):ℤ)=(q:ℤ):=by exact_mod_cast hq
  have hNZ:(N.val:ℤ)=(L:ℤ)*(M.val:ℤ):=by exact_mod_cast hN
  have hbC:(b:ℤ)=((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ):=by
    dsimp [b]
  rw [←hqZ,hbC] at hbZ
  rw [hNZ]
  linear_combination -hbZ

def rawTopNativeGaugeLiftedCellCoord432(L:ℕ)(y:LiftVector)(r:MidResidue L):LiftVector:=
  fun i=>(L:ℤ)*y i+actualCenteredMidResidue L r i


variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}

theorem rawTopNativeOriginalFineCellLiftRead432(y:LiftVector)(r:MidResidue step.L):
    (actualOldUncutPhysicalCellEquiv432 step.L step.hL hNM).symm
      (rawTopNativePeriodizeLiftSite432 (n:=M.val) y,r)=
    rawTopNativePeriodizeLiftSite432 (n:=N.val) (rawTopNativeGaugeLiftedCellCoord432 step.L y r):=by
  let C:=actualOldUncutPhysicalCellEquiv432 step.L step.hL hNM
  let x:=C.symm (rawTopNativePeriodizeLiftSite432 (n:=M.val) y,r)
  have h:C x=(rawTopNativePeriodizeLiftSite432 (n:=M.val) y,r):=C.apply_symm_apply _
  have hr:registeredResidue step.L step.hL x=r:=congrArg Prod.snd h
  have hp:nativeCenteredParent (m:=M.val) step.L x=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y):=by
    have hh:=congrArg (fun z:Site M.val×MidResidue step.L=>actualOldNativeSiteEquiv432 M z.1) h
    change actualOldNativeSiteEquiv432 M ((actualOldNativeSiteEquiv432 M).symm
      (nativeCenteredParent (m:=M.val) step.L x))=_ at hh
    rw [Equiv.apply_symm_apply] at hh
    change nativeCenteredParent (m:=M.val) step.L x=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=M.val) y) at hh
    exact hh
  rw [rawTopNativeLiftedNativeCoord432] at hp
  have he:x=rawTopNativePeriodizeLiftSite432 (n:=N.val) (rawTopNativeGaugeLiftedCellCoord432 step.L y r):=by
    have hNative:toNativeSite x=toNativeSite (rawTopNativePeriodizeLiftSite432 (n:=N.val)
      (rawTopNativeGaugeLiftedCellCoord432 step.L y r)):=by
      rw [rawTopNativeLiftedNativeCoord432]
      funext i
      obtain ⟨d,hd⟩:=actualOldFineCenteredParentLift432 step.L step.hL hNM x i
      have hpi:((nativeCenteredParent (m:=M.val) step.L x i).val:ZMod M.val)=(y i:ZMod M.val):=by
        rw [ZMod.natCast_zmod_val]
        exact congrFun hp i
      rw [←Int.cast_natCast,ZMod.intCast_eq_intCast_iff_dvd_sub] at hpi
      obtain ⟨k,hk⟩:=hpi
      have hLZ:(N.val:ℤ)=(step.L:ℤ)*(M.val:ℤ):=by exact_mod_cast hNM
      rw [hr] at hd
      have heq:((coord x i).val:ℤ)=rawTopNativeGaugeLiftedCellCoord432 step.L y r i+
          (N.val:ℤ)*(d-k):=by
        unfold rawTopNativeGaugeLiftedCellCoord432
        rw [hLZ] at hd ⊢
        linear_combination hd -(step.L:ℤ)*hk
      have heqC:=congrArg (fun z:ℤ=>(z:ZMod N.val)) heq
      change ((coord x i).val:ZMod N.val)=_
      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using heqC
    exact (actualOldNativeSiteEquiv432 N).injective hNative
  exact he

local notation "L"=>step.L
local notation "R"=>RawTopOrdinarySignedChannel432×Site N.val
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "cell"=>actualOldUncutPhysicalCellEquiv432 L step.hL hNM
abbrev RawTopNativeFineRootCellLabel432(l:ℕ):Type:=RawTopOrdinarySignedChannel432×MidResidue l
abbrev RawTopNativeCubicRootCellLabel432(l:ℕ):Type:=(RawTopNativeFineRootCellLabel432 l⊕RawTopNativeFineRootCellLabel432 l)⊕Fin 4
abbrev RawTopNativeQuarticRootCellLabel432(l:ℕ):Type:=(RawTopNativeFineRootCellLabel432 l⊕(RawTopNativeFineRootCellLabel432 l⊕RawTopNativeFineRootCellLabel432 l))⊕Fin 4

def rawTopNativeSignedRootCellTo432(cut center:RawTopOrdinaryCoordinate432 N)(p:R):NativeSite M.val×RawTopNativeFineRootCellLabel432 L:=
  let y:=cell (rawTopNativeSignedSiteEquiv432 (N:=N) cut center p.1 p.2)
  (E y.1,p.1,y.2)
def rawTopNativeSignedRootCellOf432(cut center:RawTopOrdinaryCoordinate432 N)(p:NativeSite M.val×RawTopNativeFineRootCellLabel432 L):R:=
  (p.2.1,(rawTopNativeSignedSiteEquiv432 (N:=N) cut center p.2.1).symm ((cell).symm ((E).symm p.1,p.2.2)))
def rawTopNativeSignedRootCellEquiv432(cut center:RawTopOrdinaryCoordinate432 N):R≃NativeSite M.val×RawTopNativeFineRootCellLabel432 L where
  toFun:=rawTopNativeSignedRootCellTo432 (hNM:=hNM) cut center
  invFun:=rawTopNativeSignedRootCellOf432 (hNM:=hNM) cut center
  left_inv p:=by rcases p with ⟨h,x⟩;simp [rawTopNativeSignedRootCellTo432,rawTopNativeSignedRootCellOf432]
  right_inv p:=by rcases p with ⟨x,h,r⟩;simp [rawTopNativeSignedRootCellTo432,rawTopNativeSignedRootCellOf432]
theorem rawTopNativeSignedRootCellAnchor432(cut center:RawTopOrdinaryCoordinate432 N)(p:R):
    rawTopNativeSignedAverageAnchor432 N M L cut center p=(rawTopNativeSignedRootCellEquiv432 (hNM:=hNM) cut center p).1:=by
  rcases p with ⟨h,x⟩
  change nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x)=_
  change _=E ((E).symm (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x)))
  rw [Equiv.apply_symm_apply]


def rawTopNativeSignedLiftInverseSite432(cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(z:LiftVector):LiftVector:=
  let u:=rawTopNativeSignedLiftOrigin432 cut center
  fun a=>u a+(if h.2 a then z (h.1 a)-u (h.1 a) else -(z (h.1 a)-u (h.1 a)))

theorem rawTopNativeSignedLiftInverseSiteExact432(cut center:LiftVector)(h:RawTopOrdinarySignedChannel432)(z:LiftVector):
    rawTopNativeSignedLiftSite432 cut center h (rawTopNativeSignedLiftInverseSite432 cut center h z)=z:=by
  funext j
  unfold rawTopNativeSignedLiftSite432 rawTopNativeSignedLiftInverseSite432
  dsimp only
  simp only [Equiv.apply_symm_apply]
  by_cases hb:h.2 (h.1.symm j) <;> simp [hb] <;> ring

theorem rawTopNativeSignedRootCellLiftRead432(cut center:LiftVector)(y:LiftVector)(h:RawTopOrdinarySignedChannel432)(r:MidResidue step.L):
    (rawTopNativeSignedRootCellEquiv432 (hNM:=hNM) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val))).symm
      (fun j=>(y j:ZMod M.val),(h,r))=
    (h,rawTopNativePeriodizeLiftSite432 (n:=N.val)
      (rawTopNativeSignedLiftInverseSite432 cut center h (rawTopNativeGaugeLiftedCellCoord432 step.L y r))) :=by
  change (h,(rawTopNativeSignedSiteEquiv432 (N:=N) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h).symm
    ( (cell).symm ((E).symm (fun j=>(y j:ZMod M.val)),r)))=_
  have hy:(E).symm (fun j=>(y j:ZMod M.val))=rawTopNativePeriodizeLiftSite432 (n:=M.val) y:=by
    apply (E).injective
    rw [Equiv.apply_symm_apply]
    exact (rawTopNativeLiftedNativeCoord432 y).symm
  rw [hy,rawTopNativeOriginalFineCellLiftRead432 (hNM:=hNM)]
  congr 1
  apply (rawTopNativeSignedSiteEquiv432 (N:=N) (fun j=>(cut j:ZMod N.val)) (fun j=>(center j:ZMod N.val)) h).injective
  rw [Equiv.apply_symm_apply]
  exact ((rawTopNativeSignedLiftSitePeriodize432 cut center h _).trans (congrArg (rawTopNativePeriodizeLiftSite432 (n:=N.val))
      (rawTopNativeSignedLiftInverseSiteExact432 cut center h _))).symm

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalFineCellLiftRead432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedRootCellEquiv432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedRootCellLiftRead432
