import XuGap.ActualCommonChargeCentralCore
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (Z:H→L[ℂ]H)
  (hZ:ContinuousLinearMap.adjoint Z*Z=S.cut 0)
  (hComm:∀ l:List (ActualGroundAtom F),Commute Z (actualGroundAtomCorner l))
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hZE:S.cut 0 * Z=Z)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hZ':ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint Z)*ContinuousLinearMap.adjoint Z=S.cut 0)
  (hComm':∀ l:List (ActualGroundAtom F),Commute (ContinuousLinearMap.adjoint Z) (actualGroundAtomCorner l))
  (hZE':S.cut 0 * ContinuousLinearMap.adjoint Z=ContinuousLinearMap.adjoint Z)
  (hEnergy:EnergyCut (F.susy.P 0) S.cut)

def ActualLocalChargeAction (F:ContinuumFields S.resolution ι) (Q:Module.End ℂ S.resolution.smooth):Prop:=
  ∀ A:ActualGroundAtom F,∃ q:List (ActualGroundAtom F)→₀ℂ,
    ∀ v:S.resolution.smooth,
    Q (A.field.val.act v)=
      q.sum (fun l c=>c•actualGroundAtomAct l v)+
      (if A.par then -(A.field.val.act (Q v)) else A.field.val.act (Q v))

include hZ' hComm' hZE' hEnergy in
theorem actualCommonCentral_supercharges (i:Fin 2) (v:S.resolution.smooth)
    (hQ:ActualLocalChargeAction F (F.susy.Q i))
    (hB:ActualLocalChargeAction F (F.susy.bar i)):
    let T:=actualGroundUnitaryExtend Z hZ hComm hDense hGround
    let w:S.resolution.smooth:=⟨T v,actualGroundUnitaryExtend_smooth Z hZ hComm hDense hGround hZE hTrans v⟩
    T (F.susy.Q i v:H)=(F.susy.Q i w:H) ∧
    T (F.susy.bar i v:H)=(F.susy.bar i w:H):=by
  have h0:S.cut 0 (ContinuousLinearMap.adjoint Z F.vacuum)=ContinuousLinearMap.adjoint Z F.vacuum:=
    congrArg (fun A:H→L[ℂ]H=>A F.vacuum) hZE'
  let η:= (S.input 0).includeBand (ContinuousLinearMap.adjoint Z F.vacuum)
  have hη:S.cut 0 (η:H)=(η:H):=by
    change S.cut 0 (S.cut 0 (ContinuousLinearMap.adjoint Z F.vacuum))=S.cut 0 (ContinuousLinearMap.adjoint Z F.vacuum)
    simp only [h0]
  have hVac:=actualCommonGround_charge (F:=F) hEnergy F.vacuum hGround i
  have hEta:=actualCommonGround_charge (F:=F) hEnergy η hη i
  dsimp only
  constructor
  · exact actualCommonCharge_extension_core Z hZ hComm hDense hGround hZE hTrans hZ' hComm'
      (F.susy.Q i) (F.susy.bar i) (fun u v=>(F.susy.adj_bar i u v).symm)
      hB hVac.2 hEta.2 v
  · exact actualCommonCharge_extension_core Z hZ hComm hDense hGround hZE hTrans hZ' hComm'
      (F.susy.bar i) (F.susy.Q i) (fun u v=>(F.susy.adj i u v).symm)
      hQ hVac.1 hEta.1 v

#print axioms XuGap.actualCommonCentral_supercharges
end XuGap
