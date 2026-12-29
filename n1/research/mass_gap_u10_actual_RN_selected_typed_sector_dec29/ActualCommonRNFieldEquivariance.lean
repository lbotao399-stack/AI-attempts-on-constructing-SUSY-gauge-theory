import XuGap.ActualCommonRNFieldRegister
import XuGap.TranslationWaves
import XuGap.ContinuumSector
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R:UnitResolution H} (A B:ActualRNFullFieldRegister R)

/-- Literal band column equality up to a scalar (for the original
central full-turn label relation) implies exact assembled field action. -/
theorem actualRNFieldRegister_scalar (z:ℂ) (h:∀ k,A.cols k=z•B.cols k):A.act=z•B.act:=by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change actualRNFieldTotal R A.cols v=z•actualRNFieldTotal R B.cols v
  unfold actualRNFieldTotal
  simp only [h,ContinuousLinearMap.smul_apply]
  exact (actualRNFieldColumn_summable R B.cols B.m B.K B.Knonneg B.Kbound v).tsum_const_smul z

variable {S:JointSpectrum H} (C D:ActualRNFullFieldRegister S.resolution)

/-- The actual original compact profile translation law at each bounded
full-output band propagates using the same real translation U. -/
theorem actualRNFieldRegister_translate (x:Momentum)
    (h:∀ k,S.U (splitPosition x)*C.cols k=D.cols k*S.U (splitPosition x))
    (v:S.resolution.smooth):S.translate x (C.act v)=D.act (S.translate x v):=by
  apply Subtype.ext
  change S.U (splitPosition x) (actualRNFieldTotal S.resolution C.cols v)=
    actualRNFieldTotal S.resolution D.cols (S.translate x v)
  unfold actualRNFieldTotal
  rw [(S.U (splitPosition x)).map_tsum (actualRNFieldColumn_summable S.resolution C.cols C.m C.K C.Knonneg C.Kbound v)]
  apply tsum_congr
  intro k
  have hc:Commute (S.resolution.band k) (S.U (splitPosition x)):=by
    change Commute (S.read (sliceSymbol k)) (S.read (translationWave (splitPosition x)))
    unfold Commute SemiconjBy
    rw [←S.mul (slice_bounded _) (translationWave_bounded _),←S.mul (translationWave_bounded _) (slice_bounded _)]
    exact congrArg S.read (funext fun _=>mul_comm _ _)
  change S.U (splitPosition x) (C.cols k (S.resolution.band k v))=
    D.cols k (S.resolution.band k (S.U (splitPosition x) v))
  rw [←ContinuousLinearMap.mul_apply,h k,ContinuousLinearMap.mul_apply,←ContinuousLinearMap.mul_apply (S.resolution.band k),hc.eq,ContinuousLinearMap.mul_apply]

#print axioms XuGap.actualRNFieldRegister_scalar
#print axioms XuGap.actualRNFieldRegister_translate
end XuGap
