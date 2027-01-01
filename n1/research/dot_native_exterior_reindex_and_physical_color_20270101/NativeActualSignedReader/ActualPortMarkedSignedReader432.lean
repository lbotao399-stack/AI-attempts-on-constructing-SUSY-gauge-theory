import ActualPortMarkedOldReaderWords432
import YM.CF.Sedge.Craft
/-! Direct rebind when the actual old Reader0 stores the signed ket
in its lower branch, as in Emu.Town.nac. The old op is precisely
`creed b x`, so no second sign is introduced. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000

def actualPortSignedReaderUnsign432(v:Bool×Ket n):Bool×Ket n:=
  (v.1,if v.1 then -v.2 else v.2)

def actualPortSignedReaderVector432(J:Op n)(v:Bool×Ket n):n→ℂ:=
  actualPortOldReaderVector432 J (actualPortSignedReaderUnsign432 v)

theorem actualPortSignedReaderSupport432(s:Finset n)(v:Bool×Ket n)
    (hv:acts (cutM sᶜ) v.2=if v.1 then 0 else v.2):
    actualPortOldReaderSupported432 s (actualPortSignedReaderUnsign432 v):=by
  rcases v with ⟨b,x⟩
  cases b
  · simpa [actualPortOldReaderSupported432,actualPortSignedReaderUnsign432] using hv
  · change acts (cutM sᶜ) (-x)=0
    have hx:acts (cutM sᶜ) x=0:=hv
    rw [map_neg,hx,neg_zero]

theorem actualPortSignedReaderOp432(v:Bool×Ket n):
    actualPortOldReaderOp432 (actualPortSignedReaderUnsign432 v)=creed v.1 v.2:=by
  rcases v with ⟨b,x⟩
  cases b <;> simp [actualPortOldReaderOp432,actualPortSignedReaderUnsign432,creed]

theorem actualPortSignedReaderExact432(s:Finset n)(J:Op n)(hJ:Jᵀ= -J)(hJr:cc J=J)
    (hSq:J*J= -cutM s)(hSupport:∀i r,r∉s→J i r=0)(v:Bool×Ket n)
    (hv:acts (cutM sᶜ) v.2=if v.1 then 0 else v.2):
    actualPortNativeReaderAnti432 s J (actualPortSignedReaderVector432 J v)=creed v.1 v.2:=by
  rw [actualPortSignedReaderVector432,
    actualPortOldReaderExact432 s J hJ hJr hSq hSupport _ (actualPortSignedReaderSupport432 s v hv),
    actualPortSignedReaderOp432]

theorem actualPortSignedReaderWord432(s:Finset n)(J:Op n)(hJ:Jᵀ= -J)(hJr:cc J=J)
    (hSq:J*J= -cutM s)(hSupport:∀i r,r∉s→J i r=0)(vs:List (Bool×Ket n))
    (hv:∀v∈vs,acts (cutM sᶜ) v.2=if v.1 then 0 else v.2):
    actualPortNativeReaderAntiWord432 s J (vs.map (actualPortSignedReaderVector432 J))=
      (vs.map fun v=>creed v.1 v.2).prod:=by
  induction vs with
  | nil=>rfl
  | cons v vs ih=>
    change actualPortNativeReaderAnti432 s J (actualPortSignedReaderVector432 J v)*
      actualPortNativeReaderAntiWord432 s J (vs.map (actualPortSignedReaderVector432 J))=
      creed v.1 v.2*(vs.map fun v=>creed v.1 v.2).prod
    rw [actualPortSignedReaderExact432 s J hJ hJr hSq hSupport v (hv v List.mem_cons_self),
      ih (fun u hu=>hv u (List.mem_cons_of_mem _ hu))]
end
end Paper
#print axioms Paper.actualPortSignedReaderSupport432
#print axioms Paper.actualPortSignedReaderOp432
#print axioms Paper.actualPortSignedReaderExact432
#print axioms Paper.actualPortSignedReaderWord432
