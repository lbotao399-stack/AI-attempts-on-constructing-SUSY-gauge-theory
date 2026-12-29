import XuGap.ActualCommonRNSpectralCompactUnit
noncomputable section
open Set Filter Topology
open scoped CompactlySupported
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
theorem actualCompactUnit_bounded (n:ℕ) (p:FourMomentum):‖actualCompactRealSymbol (actualCompactUnit n) p‖≤1:=by
  rw [actualCompactRealSymbol,Complex.norm_real,Real.norm_of_nonneg (actualCompactUnit_pos n p)]
  exact actualCompactUnit_le n p
theorem actualCompactUnit_original (v:H):
    Tendsto (fun n=>S.read (actualCompactRealSymbol (actualCompactUnit n)) v) atTop (𝓝 v):=by
  have hf:BoundedSymbol (fun _=> (1:ℂ)):=⟨measurable_const,1,fun _=>by simp⟩
  have hk (n:ℕ) (p:FourMomentum):‖actualCompactRealSymbol (actualCompactUnit n) p-1‖≤2:=by
    exact (norm_sub_le _ _).trans (by linarith [actualCompactUnit_bounded n p,norm_one (α:=ℂ)])
  have ht (p:FourMomentum):Tendsto (fun n=>actualCompactRealSymbol (actualCompactUnit n) p) atTop (𝓝 1):=by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [actualCompactUnit_eventual p] with n hn
    simp [actualCompactRealSymbol,hn]
  have hr:=S.strong (fun n=>actualCompactRealSymbol (actualCompactUnit n)) (fun _=>1)
    (fun n=>actualCompactRealSymbol_bounded (actualCompactUnit n)) hf hk ht v
  rw [S.one] at hr
  exact hr
#print axioms XuGap.actualCompactUnit_bounded
#print axioms XuGap.actualCompactUnit_original
end XuGap
