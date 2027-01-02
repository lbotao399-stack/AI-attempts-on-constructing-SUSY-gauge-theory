import Step05ActualNativeP2RowShell432
import Step05ActualNativeJointCellEquiv432

/-! Actual complete original P2 row cell equivalence. Fine rows use
the true signed-site affine bijection, not unsigned label substitution;
all channels, faces, F/E roles, colors and actual residue slots remain.
Noise rows use actual coarse bond, axis, color. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N M:ℕ+}
local instance p2CellN:NeZero N.val:=⟨N.ne_zero⟩
local instance p2CellM:NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "L"=>step.L
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "cell"=>actualOldUncutPhysicalCellEquiv432 L step.hL hNM
abbrev RawTopNativeP2RowCellLabel432(l:ℕ):Type:=
  (RawTopOrdinarySignedChannel432×(Fin 4→Fin l)×HistTwo×Fin 3×Bool)⊕(Fin 4×Fin 3)

def rawTopNativeP2RowCellTo432(cut center:RawTopOrdinaryCoordinate432 N):
    RawTopNativeJointRow432 N M→RawTopCoarseFourierSite432 M.val×RawTopNativeP2RowCellLabel432 L
  | .inl (h,((x,p,c),r))=>
    let y:=cell (rawTopNativeSignedSiteEquiv432 (N:=N) cut center h x)
    (E y.1,.inl (h,y.2,p,c,r))
  | .inr ((y,j),c)=>(E y,.inr (j,c))

def rawTopNativeP2RowCellOf432(cut center:RawTopOrdinaryCoordinate432 N):
    RawTopCoarseFourierSite432 M.val×RawTopNativeP2RowCellLabel432 L→RawTopNativeJointRow432 N M
  | (y,.inl (h,r,p,c,b))=>.inl (h,(((rawTopNativeSignedSiteEquiv432 (N:=N) cut center h).symm
      ((cell).symm ((E).symm y,r)),p,c),b))
  | (y,.inr (j,c))=>.inr (((E).symm y,j),c)

def rawTopNativeP2RowCellEquiv432(cut center:RawTopOrdinaryCoordinate432 N):
    RawTopNativeJointRow432 N M≃RawTopCoarseFourierSite432 M.val×RawTopNativeP2RowCellLabel432 L where
  toFun:=rawTopNativeP2RowCellTo432 (hNM:=hNM) cut center
  invFun:=rawTopNativeP2RowCellOf432 (hNM:=hNM) cut center
  left_inv p:=by
    cases p with
    | inl q=>rcases q with ⟨h,⟨x,p,c⟩,b⟩;simp [rawTopNativeP2RowCellTo432,rawTopNativeP2RowCellOf432]
    | inr q=>rcases q with ⟨⟨y,j⟩,c⟩;simp [rawTopNativeP2RowCellTo432,rawTopNativeP2RowCellOf432]
  right_inv q:=by
    rcases q with ⟨y,r⟩
    cases r with
    | inl p=>rcases p with ⟨h,r,p,c,b⟩;simp [rawTopNativeP2RowCellTo432,rawTopNativeP2RowCellOf432]
    | inr p=>rcases p with ⟨j,c⟩;simp [rawTopNativeP2RowCellTo432,rawTopNativeP2RowCellOf432]

theorem rawTopNativeP2RowCellAnchor432(cut center:RawTopOrdinaryCoordinate432 N)(p:RawTopNativeJointRow432 N M):
    rawTopNativeP2RowAnchor432 N M L cut center p=
      (rawTopNativeP2RowCellEquiv432 (hNM:=hNM) cut center p).1:=by
  cases p with
  | inl q=>
    rcases q with ⟨h,⟨x,p,c⟩,b⟩
    change nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x)=_
    change _=E ((E).symm (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x)))
    rw [Equiv.apply_symm_apply]
  | inr q=>rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2RowCellEquiv432
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2RowCellAnchor432
