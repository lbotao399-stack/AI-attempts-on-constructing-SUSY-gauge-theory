import XuGap.ActualOriginalWindowGaugeCompletedFullStep
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {i r:Type} [Fintype i] [Fintype r] [DecidableEq i]
/-- Original no-hole affine rows (10.18),(10.28). The real selected
mean may be a window approximation, hence retain its actual
stationarity defect e=A aBar+j. The flat rooted row at identity
annihilates the true linear restoring input aLin by original
(10.28). The nonlinear residual consists of one row change times
aLin, one affine-source Taylor error, and the original window
stationarity error. No independently chosen mean. -/
theorem actualOriginalShortMeanResidual_exact
    (L L0:Matrix r i ℝ) (Ai:Matrix i i ℝ)
    (f f1:r→ℝ) (aBar aLin e:i→ℝ)
    (hAi:Ai*(L.transpose*L)=1)
    (he:(L.transpose*L).mulVec aBar+L.transpose.mulVec f=e)
    (hflat:L0.mulVec aLin+f1=0):
    aBar-aLin=Ai.mulVec (e-L.transpose.mulVec ((L-L0).mulVec aLin+(f-f1))):=by
  have hLin:L.mulVec aLin+f=(L-L0).mulVec aLin+(f-f1):=by
    rw [Matrix.sub_mulVec]
    abel_nf
    have hf:L0.mulVec aLin= -f1:=eq_neg_of_add_eq_zero_left hflat
    rw [hf]
    abel
  have h:(e-L.transpose.mulVec (L.mulVec aLin+f))=(L.transpose*L).mulVec (aBar-aLin):=by
    rw [←he,Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_sub]
    abel
  symm
  rw [←hLin,h,Matrix.mulVec_mulVec,hAi,Matrix.one_mulVec]
#print axioms actualOriginalShortMeanResidual_exact
end
end XuGap
