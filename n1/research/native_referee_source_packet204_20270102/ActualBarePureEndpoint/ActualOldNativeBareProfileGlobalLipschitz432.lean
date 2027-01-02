import ActualOldNativeBareCutProjectionPaths432
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace Step17Source.Occupied.Marked
open Set Filter
open scoped Topology
noncomputable section
set_option quotPrecheck false
private theorem actualOldNativeBareProfileOne432(x:ℝ)(h:x≤1):actualOldNativeBareBlockProfile432 x=1:=by
  unfold actualOldNativeBareBlockProfile432
  exact Real.smoothTransition.one_of_one_le (by linarith)
private theorem actualOldNativeBareProfileZero432(x:ℝ)(h:4≤x):actualOldNativeBareBlockProfile432 x=0:=by
  unfold actualOldNativeBareBlockProfile432
  exact Real.smoothTransition.zero_of_nonpos (by linarith)
private theorem actualOldNativeBareProfileDerivativeOutside432 {x:ℝ}
    (hx:x<1 ∨ 4<x):deriv actualOldNativeBareBlockProfile432 x=0:=by
  rcases hx with hx|hx
  · have he:actualOldNativeBareBlockProfile432 =ᶠ[𝓝 x] (fun _=> (1:ℝ)):=by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact actualOldNativeBareProfileOne432 y hy.le
    rw [he.deriv_eq,deriv_const]
  · have he:actualOldNativeBareBlockProfile432 =ᶠ[𝓝 x] (fun _=> (0:ℝ)):=by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact actualOldNativeBareProfileZero432 y hy.le
    rw [he.deriv_eq,deriv_const]

theorem actualOldNativeBareProfileGlobalLipschitz432 :
    ∃ M:ℝ, 0≤M ∧ ∀ x y:ℝ,
      |actualOldNativeBareBlockProfile432 x-actualOldNativeBareBlockProfile432 y|≤M*|x-y|:=by
  have hs:ContDiff ℝ 1 actualOldNativeBareBlockProfile432:=by
    unfold actualOldNativeBareBlockProfile432
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 3)
  have hc:Continuous (fun x:ℝ=>‖deriv actualOldNativeBareBlockProfile432 x‖):=
    (hs.continuous_deriv (by simp)).norm
  have hb:=isCompact_Icc.bddAbove_image (K:=Icc (1:ℝ) 4) hc.continuousOn
  obtain ⟨B,hB⟩:=hb
  let M:=max B 0
  have hM:0≤M:=le_max_right _ _
  have hderiv:∀ x:ℝ,‖deriv actualOldNativeBareBlockProfile432 x‖≤M:=by
    intro x
    by_cases hx: x∈Icc (1:ℝ) 4
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · have h: x<1 ∨ 4<x:=by simp only [mem_Icc,not_and_or,not_le] at hx;exact hx
      rw [actualOldNativeBareProfileDerivativeOutside432 h,norm_zero]; exact hM
  refine ⟨M,hM,?_⟩
  intro x y
  have hdiff:∀ z:ℝ, DifferentiableAt ℝ actualOldNativeBareBlockProfile432 z:=
    fun z=>(hs.differentiable (by simp)).differentiableAt
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le (s:=univ)
    (fun z _=>hdiff z) (fun z _=>hderiv z) (convex_univ) (mem_univ y) (mem_univ x)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProfileGlobalLipschitz432
