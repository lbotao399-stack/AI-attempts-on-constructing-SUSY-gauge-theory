import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Local differentiation of a series along a fixed real direction. The common bound controls both levels without imposing a measurable structure on the words. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Filter Topology
variable {I E F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem line_series (u v : E) (f g : I → E → F) {B : I → ℝ} (s : Summable B)
    (h : ∀ᶠ w in 𝓝 u, ∀ i,
      HasDerivAt (fun t : ℝ => f i (w + t • v)) (g i w) 0 ∧
      ‖f i w‖ ≤ B i ∧ ‖g i w‖ ≤ B i) :
    Summable (fun i => f i u) ∧ Summable (fun i => g i u) ∧
    HasDerivAt (fun t : ℝ => ∑' i, f i (u + t • v)) (∑' i, g i u) 0 := by
  let a := fun t : ℝ => u + t • v
  have e : a 0 = u := by simp [a]
  have ta : Tendsto a (𝓝 0) (𝓝 u) := by
    have ha : Continuous a := by unfold a; fun_prop
    exact e ▸ ha.continuousAt (x := 0)
  have start := s.of_norm_bounded (f := fun i => f i u) (fun i => (h.self_of_nhds i).2.1)
  refine ⟨start,s.of_norm_bounded (fun i => (h.self_of_nhds i).2.2),?_⟩
  obtain ⟨r,hr,ok⟩ := Metric.mem_nhds_iff.mp (ta.eventually h)
  have z := Metric.mem_ball_self (x := (0:ℝ)) hr
  have diff (i : I) (t : ℝ) (ht : t ∈ Metric.ball 0 r) :
      HasDerivAt (fun x => f i (a x)) (g i (a t)) t := by
    have ht' := (ok ht i).1
    rw [← sub_self t] at ht'
    convert! ht'.comp_sub_const t t using 1
    funext x
    simp only [a,add_assoc,← add_smul,add_sub_cancel]
  have st := hasDerivAt_tsum_of_isPreconnected (g' := fun i x => g i (a x)) s
    Metric.isOpen_ball (convex_ball 0 r).isPreconnected diff
    (fun i _ ht => (ok ht i).2.2) z (by simpa only [e] using start) z
  simpa only [e] using st

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.line_series
