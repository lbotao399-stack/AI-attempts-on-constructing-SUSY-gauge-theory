import XuGap.ActualDiagonalPointFromGraph
import XuGap.ActualSectorsSameRead
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)

/-- Literal graph commutation plus actual translation commutation are
enough for point-corner commutation; adjoint cut commutation is derived. -/
theorem actualDiagonalPoint_translationGraph (X:H→L[ℂ]H)
    (hX:GraphComm S.resolution.dense (F.fields univ) X)
    (hU:∀ y:FourMomentum,Commute X (S.U y))
    (e:ℝ) (i:ι) (x:Momentum):Commute X (physicalPoint (F.form i) e x):=by
  have hCut:Commute X (S.cut e):=actualSectorsReadComm S X hU (energySymbol_bounded e)
  have hA:ContinuousLinearMap.adjoint (S.cut e)=S.cut e:=by
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right,(S.cut_band e).hermitian]
  have hAdj:Commute (ContinuousLinearMap.adjoint X) (S.cut e):=by
    have h:=congrArg ContinuousLinearMap.adjoint hCut.eq
    change ContinuousLinearMap.adjoint (X.comp (S.cut e))=
      ContinuousLinearMap.adjoint ((S.cut e).comp X) at h
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,hA] at h
    exact h.symm
  exact actualDiagonalPoint_graphComm F X hX e hCut hAdj i x

#print axioms XuGap.actualDiagonalPoint_translationGraph
end XuGap
