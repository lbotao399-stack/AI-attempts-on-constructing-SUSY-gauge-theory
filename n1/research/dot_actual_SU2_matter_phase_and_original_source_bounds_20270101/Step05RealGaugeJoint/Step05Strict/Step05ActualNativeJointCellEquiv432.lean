import Step05ActualNativeBlochOriginalBlockCore432

/-! The actual full real native joint tangent has exactly one
coarse frame slot and L^4×4 fine slots per color and coarse
cell. The equivalence is the original physical cell bijection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "L"=>step.L
local notation "E"=>actualOldNativeSiteEquiv432 M
local notation "cell"=>actualOldUncutPhysicalCellEquiv432 L step.hL hNM

def rawTopNativeJointCellOf432(y:RawTopCoarseFourierSite432 M.val)(i:RawTopBlochSlot432 L)(c:Fin 3):
    RawTopOriginalJointTangent432 N M:=
  match i with
  | .inl (r,j)=>.inl (((cell).symm ((E).symm y,r),j),c)
  | .inr _=>.inr ((E).symm y,c)

def rawTopNativeJointCellTo432(i:RawTopOriginalJointTangent432 N M):
    RawTopCoarseFourierSite432 M.val×RawTopBlochSlot432 L×Fin 3:=
  match i with
  | .inl ((x,j),c)=>(E (cell x).1,.inl ((cell x).2,j),c)
  | .inr (y,c)=>(E y,.inr (),c)

def rawTopNativeJointCellEquiv432:RawTopOriginalJointTangent432 N M≃
    (RawTopCoarseFourierSite432 M.val×RawTopBlochSlot432 L×Fin 3) where
  toFun:=rawTopNativeJointCellTo432 (hNM:=hNM)
  invFun x:=rawTopNativeJointCellOf432 (hNM:=hNM) x.1 x.2.1 x.2.2
  left_inv x:=by
    cases x with
    | inl x=>rcases x with ⟨⟨x,j⟩,c⟩;simp [rawTopNativeJointCellTo432,rawTopNativeJointCellOf432]
    | inr y=>rcases y with ⟨y,c⟩;simp [rawTopNativeJointCellTo432,rawTopNativeJointCellOf432]
  right_inv x:=by
    rcases x with ⟨y,i,c⟩
    cases i with
    | inl x=>rcases x with ⟨r,j⟩;simp [rawTopNativeJointCellTo432,rawTopNativeJointCellOf432]
    | inr x=>cases x;simp [rawTopNativeJointCellTo432,rawTopNativeJointCellOf432]

theorem rawTopNativeBlockOfJointCell432(p:RawTopOriginalJointTangent432 N M→ℝ)(c:Fin 3)
    (y:RawTopCoarseFourierSite432 M.val)(i:RawTopBlochSlot432 L):
    rawTopNativeBlockOfJoint432 (hNM:=hNM) p c y i=(p (rawTopNativeJointCellOf432 (hNM:=hNM) y i c):ℂ):=by
  cases i with
  | inl x=>rcases x with ⟨r,j⟩;rfl
  | inr x=>rfl

theorem rawTopNativeJointCellSum432(f:RawTopOriginalJointTangent432 N M→ℝ):
    ∑p,f p=∑y:RawTopCoarseFourierSite432 M.val,∑i:RawTopBlochSlot432 L,∑c:Fin 3,
      f (rawTopNativeJointCellOf432 (hNM:=hNM) y i c):=by
  calc
    _=∑p:RawTopCoarseFourierSite432 M.val×RawTopBlochSlot432 L×Fin 3,
        f (rawTopNativeJointCellOf432 (hNM:=hNM) p.1 p.2.1 p.2.2):=
      Fintype.sum_equiv (rawTopNativeJointCellEquiv432 (hNM:=hNM)) _ _
        (fun p=>congrArg f ((rawTopNativeJointCellEquiv432 (hNM:=hNM)).left_inv p).symm)
    _=_:=by rw [Fintype.sum_prod_type];simp_rw [Fintype.sum_prod_type]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointCellEquiv432
#print axioms Step17Source.Occupied.Marked.rawTopNativeJointCellSum432
