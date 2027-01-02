import Step05ActualNativePhysicalAllCellEquiv432
import Step05ActualNativeActualRootedTensorFamily432
import Step05ActualNativeActualPhysicalRootedP3P4Price432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N M:ℕ+}
local instance rootCellN:NeZero N.val:=⟨N.ne_zero⟩
local instance rootCellM:NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "L"=>step.L
local notation "R"=>RawTopOrdinarySignedChannel432×Site N.val
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "cell"=>actualOldUncutPhysicalCellEquiv432 L step.hL hNM
local notation "cent"=>(fun (_:Fin 4)=>(((step.L-1)/2:ℕ):ZMod N.val))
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

def rawTopNativeNoiseRootCellEquiv432:Link M.val≃NativeSite M.val×Fin 4 where
  toFun p:=(E p.1,p.2)
  invFun p:=((E).symm p.1,p.2)
  left_inv p:=by cases p;simp
  right_inv p:=by cases p;simp

def rawTopNativePhysicalCubicRootCellEquiv432(cut:RawTopOrdinaryCoordinate432 N):((R⊕R)⊕Link M.val)≃NativeSite M.val×RawTopNativeCubicRootCellLabel432 L:=
  rawTopNativeSumCellEquiv432 (rawTopNativeSumCellEquiv432 (rawTopNativeSignedRootCellEquiv432 (hNM:=hNM) cut cent)
    (rawTopNativeSignedRootCellEquiv432 (hNM:=hNM) cut 0)) rawTopNativeNoiseRootCellEquiv432

def rawTopNativePhysicalQuarticRootCellEquiv432(cut:RawTopOrdinaryCoordinate432 N):((R⊕(R⊕R))⊕Link M.val)≃NativeSite M.val×RawTopNativeQuarticRootCellLabel432 L:=
  rawTopNativeSumCellEquiv432 (rawTopNativeSumCellEquiv432 (rawTopNativeSignedRootCellEquiv432 (hNM:=hNM) cut cent)
    (rawTopNativeSumCellEquiv432 (rawTopNativeSignedRootCellEquiv432 (hNM:=hNM) cut 0)
      (rawTopNativeSignedRootCellEquiv432 (hNM:=hNM) cut 0))) rawTopNativeNoiseRootCellEquiv432

theorem rawTopNativePhysicalCubicRootCellAnchor432(cut:RawTopOrdinaryCoordinate432 N)(p:(R⊕R)⊕Link M.val):
    rawTopNativeActualPhysicalCubicAnchor432 (N:=N) (M:=M) (step:=step) cut p=(rawTopNativePhysicalCubicRootCellEquiv432 (hNM:=hNM) cut p).1:=by
  rcases p with (p|p)|p
  · exact rawTopNativeSignedRootCellAnchor432 (hNM:=hNM) cut cent p
  · exact rawTopNativeSignedRootCellAnchor432 (hNM:=hNM) cut 0 p
  · rfl

theorem rawTopNativePhysicalQuarticRootCellAnchor432(cut:RawTopOrdinaryCoordinate432 N)(p:(R⊕(R⊕R))⊕Link M.val):
    rawTopNativeActualPhysicalQuarticAnchor432 (N:=N) (M:=M) (step:=step) cut p=(rawTopNativePhysicalQuarticRootCellEquiv432 (hNM:=hNM) cut p).1:=by
  rcases p with (p|(p|p))|p
  · exact rawTopNativeSignedRootCellAnchor432 (hNM:=hNM) cut cent p
  · exact rawTopNativeSignedRootCellAnchor432 (hNM:=hNM) cut 0 p
  · exact rawTopNativeSignedRootCellAnchor432 (hNM:=hNM) cut 0 p
  · rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedRootCellEquiv432
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedRootCellAnchor432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalCubicRootCellAnchor432
#print axioms Step17Source.Occupied.Marked.rawTopNativePhysicalQuarticRootCellAnchor432
