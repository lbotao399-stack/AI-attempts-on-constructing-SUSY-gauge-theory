import XuGap.ActualCommonRNSpectralCompactComplexSquare
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
open Set Filter Topology MeasureTheory
open scoped CompactlySupported InnerProductSpace
namespace XuGap
variable (μ:Measure FourMomentum) [μ.Regular]

theorem actualCompactMemLp (f:C_c(FourMomentum,ℂ)):MemLp (⇑f) 2 μ:=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

def actualCompactToLp (f:C_c(FourMomentum,ℂ)):Lp ℂ 2 μ:=
  (actualCompactMemLp μ f).toLp (⇑f)

theorem actualCompactToLp_denseRange : DenseRange (actualCompactToLp μ):=by
  rw [Metric.denseRange_iff]
  intro g ε hε
  obtain ⟨f,hSupport,hDist,hCont,hMem⟩:=
    (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num: (2:ENNReal)≠⊤)
      (ENNReal.ofReal_ne_zero_iff.mpr (by linarith:0<ε/2))
  let c:C_c(FourMomentum,ℂ):=⟨⟨f,hCont⟩,hSupport⟩
  refine ⟨c,?_⟩
  have he:edist g (actualCompactToLp μ c)≤ENNReal.ofReal (ε/2):=by
    unfold actualCompactToLp
    rw [←Lp.toLp_coeFn g (Lp.memLp g),Lp.edist_toLp_toLp]
    exact hDist
  have hh:edist g (actualCompactToLp μ c)<ENNReal.ofReal ε:=
    he.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith:0<ε)).2 (by linarith))
  rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hε] at hh
  simpa [dist_comm] using hh
theorem actualCompactToLp_sub (f g:C_c(FourMomentum,ℂ)):
    actualCompactToLp μ (f-g)=actualCompactToLp μ f-actualCompactToLp μ g:=by
  exact MemLp.toLp_sub (actualCompactMemLp μ f) (actualCompactMemLp μ g)

theorem actualCompactToLp_square (f:C_c(FourMomentum,ℂ)):
    ‖actualCompactToLp μ f‖^2=∫ q,‖f q‖^2 ∂μ:=by
  let g:=actualCompactToLp μ f
  have h:=congrArg RCLike.re (L2.inner_def (𝕜:=ℂ) g g)
  rw [←integral_re (L2.integrable_inner _ _),inner_self_eq_norm_sq] at h
  change ‖g‖^2=∫ q,‖f q‖^2 ∂μ
  rw [h]
  apply integral_congr_ae
  have hg:=MemLp.coeFn_toLp (actualCompactMemLp μ f)
  filter_upwards [hg] with q hq
  change RCLike.re ⟪g q,g q⟫_ℂ=‖f q‖^2
  rw [inner_self_eq_norm_sq]
  change g q=f q at hq
  rw [hq]

#print axioms XuGap.actualCompactToLp_denseRange
#print axioms XuGap.actualCompactToLp_sub
#print axioms XuGap.actualCompactToLp_square
end XuGap
