import ActualPortMarkedReaderSource432
/-! Exact old-reader word conversion with literal chirality support.
The old source convention is create x in the upper half and remove(-x)
in the lower half, which is the `nac`/`ton` source-body convention.
The supplied support is the original cut action, not a guessed label. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 600000

def actualPortOldReaderVector432(J:Op n)(v:Bool×Ket n):n→ℂ:=
  if v.1 then actualPortMarkedLowerReaderSource432 J v.2 else actualPortMarkedUpperReaderSource432 v.2

def actualPortOldReaderOp432(v:Bool×Ket n):FC n:=if v.1 then remove (-v.2) else create v.2

def actualPortOldReaderSupported432(s:Finset n)(v:Bool×Ket n):Prop:=
  acts (cutM sᶜ) v.2=if v.1 then 0 else v.2

theorem actualPortOldReaderExact432(s:Finset n)(J:Op n)(hJ:Jᵀ= -J)(hJr:cc J=J)
    (hSq:J*J= -cutM s)(hSupport:∀i r,r∉s→J i r=0)(v:Bool×Ket n)
    (hv:actualPortOldReaderSupported432 s v):
    actualPortNativeReaderAnti432 s J (actualPortOldReaderVector432 J v)=actualPortOldReaderOp432 v:=by
  rcases v with ⟨b,x⟩
  cases b
  · unfold actualPortOldReaderVector432 actualPortOldReaderOp432
    simp only [Bool.false_eq_true,if_false]
    apply actualPortMarkedUpperReader432
    intro i hi
    have h:=congrArg (fun y:Ket n=>y.ofLp i) hv
    change (acts (cutM sᶜ) x).ofLp i=x.ofLp i at h
    rw [cut_apply,if_neg (by simpa using hi)] at h
    exact h.symm
  · unfold actualPortOldReaderVector432 actualPortOldReaderOp432
    simp only [if_true]
    apply actualPortMarkedLowerReader432 s J x hJ hJr hSq hSupport
    intro i hi
    have h:=congrArg (fun y:Ket n=>y.ofLp i) hv
    change (acts (cutM sᶜ) x).ofLp i=0 at h
    rwa [cut_apply,if_pos (mem_compl.mpr hi)] at h

theorem actualPortOldReaderWordExact432(s:Finset n)(J:Op n)(hJ:Jᵀ= -J)(hJr:cc J=J)
    (hSq:J*J= -cutM s)(hSupport:∀i r,r∉s→J i r=0)(vs:List (Bool×Ket n))
    (hv:∀v∈vs,actualPortOldReaderSupported432 s v):
    actualPortNativeReaderAntiWord432 s J (vs.map (actualPortOldReaderVector432 J))=
      (vs.map actualPortOldReaderOp432).prod:=by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change actualPortNativeReaderAnti432 s J (actualPortOldReaderVector432 J v)*
      actualPortNativeReaderAntiWord432 s J (vs.map (actualPortOldReaderVector432 J))=
      actualPortOldReaderOp432 v*(vs.map actualPortOldReaderOp432).prod
    rw [actualPortOldReaderExact432 s J hJ hJr hSq hSupport v (hv v List.mem_cons_self),ih (fun u hu=>hv u (List.mem_cons_of_mem _ hu))]
end
end Paper
#print axioms Paper.actualPortOldReaderExact432
#print axioms Paper.actualPortOldReaderWordExact432
