import Step05ActualBareRadialCapVectorDelta432
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! Uniform scalar Lipschitz coefficient exists for the actual smooth
plateau profile; no external smoothness or derivative constant assumed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Set Filter
open scoped Topology

private theorem actualBareProfileDerivativeOutside432 {x:ℝ}
    (hx:x<1 ∨ 4<x):deriv actualBareBlockProfile x=0:=by
  rcases hx with hx|hx
  · have he:actualBareBlockProfile =ᶠ[𝓝 x] (fun _=> (1:ℝ)):=by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact actualBareBlockProfile_one y hy.le
    rw [he.deriv_eq,deriv_const]
  · have he:actualBareBlockProfile =ᶠ[𝓝 x] (fun _=> (0:ℝ)):=by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact actualBareBlockProfile_zero y hy.le
    rw [he.deriv_eq,deriv_const]

theorem actualBareProfileGlobalLipschitz432 :
    ∃ M:ℝ, 0≤M ∧ ∀ x y:ℝ,
      |actualBareBlockProfile x-actualBareBlockProfile y|≤M*|x-y|:=by
  have hs:=actualBareBlockProfile_smooth 1
  have hc:Continuous (fun x:ℝ=>‖deriv actualBareBlockProfile x‖):=
    (hs.continuous_deriv (by simp)).norm
  have hb:=isCompact_Icc.bddAbove_image (K:=Icc (1:ℝ) 4) hc.continuousOn
  obtain ⟨B,hB⟩:=hb
  let M:=max B 0
  have hM:0≤M:=le_max_right _ _
  have hderiv:∀ x:ℝ,‖deriv actualBareBlockProfile x‖≤M:=by
    intro x
    by_cases hx: x∈Icc (1:ℝ) 4
    · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · have h: x<1 ∨ 4<x:=by simp only [mem_Icc,not_and_or,not_le] at hx;exact hx
      rw [actualBareProfileDerivativeOutside432 h,norm_zero]; exact hM
  refine ⟨M,hM,?_⟩
  intro x y
  have hdiff:∀ z:ℝ, DifferentiableAt ℝ actualBareBlockProfile z:=
    fun z=>(hs.differentiable (by simp)).differentiableAt
  rw [←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact norm_image_sub_le_of_norm_deriv_le (s:=univ)
    (fun z _=>hdiff z) (fun z _=>hderiv z) (convex_univ) (mem_univ y) (mem_univ x)

theorem actualBareRadialCapUniformDelta432 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]:
    ∃ C:ℝ,0≤C ∧ ∀ (λ:ℝ),0<λ→∀ v w:E,
      ‖actualBareRadialCapVector432 λ v-actualBareRadialCapVector432 λ w‖≤C*‖v-w‖:=by
  obtain ⟨M,hM,hLip⟩:=actualBareProfileGlobalLipschitz432
  exact ⟨max 2 (1+18*M),by positivity,
    fun λ hλ v w=>actualBareRadialCapVectorDelta432 λ hλ M hM hLip v w⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBareProfileGlobalLipschitz432
#print axioms Step17Source.Occupied.Marked.actualBareRadialCapUniformDelta432
