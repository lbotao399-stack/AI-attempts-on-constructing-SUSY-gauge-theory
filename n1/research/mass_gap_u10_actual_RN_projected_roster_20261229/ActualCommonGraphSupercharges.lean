import XuGap.ActualCommonGraphChargeCore
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (X:H→L[ℂ]H)
  (hX:GraphComm S.resolution.dense (F.fields univ) X)
  (hEnergy:EnergyCut (F.susy.P 0) S.cut)

include hDense hGround hTrans hX hEnergy in
theorem actualCommonGraph_supercharges (i:Fin 2) (v:S.resolution.smooth)
    (hQ:ActualLocalChargeAction F (F.susy.Q i))
    (hB:ActualLocalChargeAction F (F.susy.bar i)):
    let w:S.resolution.smooth:=⟨X v,actualCommonGraph_smooth F hDense hGround (actualCommonGraph_atomCovariant hTrans) X hX v⟩
    X (F.susy.Q i v:H)=(F.susy.Q i w:H) ∧
    X (F.susy.bar i v:H)=(F.susy.bar i w:H):=by
  have h0:=actualCommonGraph_groundImage hDense hGround hTrans _ (actualCommonGraph_adjoint X hX)
  let η:= (S.input 0).includeBand (ContinuousLinearMap.adjoint X F.vacuum)
  have hη:S.cut 0 (η:H)=(η:H):=by
    change S.cut 0 (S.cut 0 (ContinuousLinearMap.adjoint X F.vacuum))=S.cut 0 (ContinuousLinearMap.adjoint X F.vacuum)
    simp only [h0]
  have hVac:=actualCommonGround_charge (F:=F) hEnergy F.vacuum hGround i
  have hEta:=actualCommonGround_charge (F:=F) hEnergy η hη i
  dsimp only
  constructor
  · exact actualCommonGraph_chargeCore hDense hGround hTrans X hX
      (F.susy.Q i) (F.susy.bar i) (fun u v=>(F.susy.adj_bar i u v).symm)
      hB hVac.2 hEta.2 v
  · exact actualCommonGraph_chargeCore hDense hGround hTrans X hX
      (F.susy.bar i) (F.susy.Q i) (fun u v=>(F.susy.adj i u v).symm)
      hQ hVac.1 hEta.1 v

#print axioms XuGap.actualCommonGraph_supercharges
end XuGap
