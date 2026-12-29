import XuGap.ActualCommonGraphColumn
import XuGap.ActualCommonCentralProbability
import XuGap.SmoothInput
noncomputable section
open Set MeasureTheory
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))

include P hDense hGround hTrans in
/-- Literal actual compact field input column on each finite energy cut
commutes the actual center. Unlike a point-form corner, its output
is the full physical Hilbert vector, not another input cut. -/
theorem actualRNCentralSmearInput (A:Set Λ) (hA:MeasurableSet A) (i:ι) (f:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (e:ℝ):
    Commute (p A) ((F.smear i f).inputOp (S:=S) e):=by
  let F0:F.fields univ:=⟨F.smear i f,i,f,hf,subset_univ _,rfl⟩
  let hAtom:=actualCommonGraph_atomCovariant hTrans
  have hX:=P.graph A hA
  have hC:Commute (p A) (S.cut e):=
    actualSectorsReadComm S (p A) (actualCommonGraph_U F hDense hGround hAtom (p A) hX) (energySymbol_bounded e)
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,CoreField.input_value,CoreField.input_value]
  have ha:=actualCommonGraph_atom F hDense hGround hAtom (p A) hX F0 ((S.input e).includeBand v)
  have hEq:((S.input e).includeBand (p A v):S.resolution.smooth)=
      ⟨p A ((S.input e).includeBand v:H),
        actualCommonGraph_smooth F hDense hGround hAtom (p A) hX ((S.input e).includeBand v)⟩:=by
    apply Subtype.ext
    change S.cut e (p A v)=p A (S.cut e v)
    exact congrArg (fun T:H→L[ℂ]H=>T v) hC.eq.symm
  rw [hEq]
  exact ha

#print axioms XuGap.actualRNCentralSmearInput
end XuGap
