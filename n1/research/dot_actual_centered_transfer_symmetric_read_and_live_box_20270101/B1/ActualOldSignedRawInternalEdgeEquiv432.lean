import ActualOldSignedNativeRawPhysicalRoute432

/-! Actual old raw patch positive internal edge reindex:
the literal lifted endpoints, swapping order under a negative
axis, preserve true rectangle membership. This supplies
a complete finite eligibility-edge permutation, not a
boundary count or observed failure roster. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable (lift:I→LiftVector)(P:I≃I)(h:ActualStationaryHChannel)
variable (hLift:∀i,lift(P i)=actualStationaryHLift h (lift i))

theorem actualOldSignedLiftAdd432(x y:LiftVector):
    actualStationaryHLift h (x+y)=actualStationaryHLift h x+actualStationaryHLift h y:=by
  funext j
  by_cases hs:h.2 (h.1.symm j) <;> simp [actualStationaryHLift,hs] <;> abel

theorem actualOldSignedLiftUnit432(i:Fin 4):
    actualStationaryHLift h (actualOldRawPatchUnit432 i)=
      if h.2 i then actualOldRawPatchUnit432 (h.1 i) else -actualOldRawPatchUnit432 (h.1 i):=by
  funext j
  by_cases hs:h.2 i <;> by_cases hj:j=h.1 i <;>
    simp [actualStationaryHLift,actualOldRawPatchUnit432,hs,hj,Equiv.symm_apply_eq]

def actualOldSignedRawPatchEdgeMove432(e:ActualOldRawPatchEdge432 lift):
    ActualOldRawPatchEdge432 lift:=by
  let i:=e.val.1
  let j:=e.val.2.1
  let μ:=e.val.2.2
  have h0:=congrArg (actualStationaryHLift h) e.property
  rw [actualOldSignedLiftAdd432,←hLift,←hLift,actualOldSignedLiftUnit432] at h0
  by_cases hs:h.2 μ
  · refine ⟨(P i,P j,h.1 μ),?_⟩
    simpa [i,j,μ,hs] using h0
  · refine ⟨(P j,P i,h.1 μ),?_⟩
    have h1:lift(P j)=lift(P i)-actualOldRawPatchUnit432 (h.1 μ):=by
      simpa [i,j,μ,hs,sub_eq_add_neg] using h0
    exact eq_add_of_sub_eq (by simpa using h1.symm)

def actualOldSignedRawPatchEdgeInv432(e:ActualOldRawPatchEdge432 lift):
    ActualOldRawPatchEdge432 lift:=by
  let i:=P.symm e.val.1
  let j:=P.symm e.val.2.1
  let μ:=h.1.symm e.val.2.2
  have h_inj:Function.Injective (actualStationaryHLift h):=by
    intro x y he
    funext k
    have hh:=congrFun he (h.1 k)
    by_cases hk:h.2 k <;> simpa [actualStationaryHLift,hk] using hh
  have h0:actualStationaryHLift h (lift j)=
    actualStationaryHLift h (lift i)+actualOldRawPatchUnit432 (h.1 μ):=by
    rw [←hLift,←hLift]
    simpa [i,j,μ] using e.property
  by_cases hs:h.2 μ
  · refine ⟨(i,j,μ),h_inj ?_⟩
    rw [actualOldSignedLiftAdd432,actualOldSignedLiftUnit432,if_pos hs]
    exact h0
  · refine ⟨(j,i,μ),h_inj ?_⟩
    rw [actualOldSignedLiftAdd432,actualOldSignedLiftUnit432,if_neg hs,h0]
    abel

def actualOldSignedRawPatchEdgeEquiv432:ActualOldRawPatchEdge432 lift≃ActualOldRawPatchEdge432 lift where
  toFun:=actualOldSignedRawPatchEdgeMove432 lift P h hLift
  invFun:=actualOldSignedRawPatchEdgeInv432 lift P h hLift
  left_inv e:=by
    apply Subtype.ext
    by_cases hs:h.2 e.val.2.2 <;>
      simp [actualOldSignedRawPatchEdgeMove432,actualOldSignedRawPatchEdgeInv432,hs]
  right_inv e:=by
    apply Subtype.ext
    by_cases hs:h.2 (h.1.symm e.val.2.2) <;>
      simp [actualOldSignedRawPatchEdgeMove432,actualOldSignedRawPatchEdgeInv432,hs]

end
end Step17Source.Occupied.Marked
