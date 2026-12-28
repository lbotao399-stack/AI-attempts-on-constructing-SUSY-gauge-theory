import D4Bridge.FluxSeries

/-! Pass a pointwise limit through the image of a single finite-dimensional truncation. Bounded scale factors preserve that truncation. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate
variable {I V : Type} [AddCommGroup V] [Module ℂ V]
    (P₀ : Separated I V) (q : Module.End ℂ V)

theorem flux_scale {f : ℕ → I → ℂ} (h : f ∈ fluxSeries P₀ q)
    {r : ℕ → ℂ} {l : ℂ} (b : Tendsto r atTop (𝓝 l)) :
    (fun n => r n • f n) ∈ fluxSeries P₀ q := by
  obtain ⟨E,d,Y,m,h⟩ := h
  refine ⟨E,d,fun n => r n • Y n,fun n => E.smul_mem _ (m n),fun i => ?_⟩
  simpa only [Pi.smul_apply,map_smul,← smul_sub,smul_zero] using b.smul (h i)

theorem flux_transpose {f : ℕ → I → ℂ} {move : I → I}
    (step : ∀ i v, P₀.eval i (q v) = P₀.eval (move i) v)
    (h : f ∈ fluxSeries P₀ 1) :
    (fun n i => f n (move i)) ∈ fluxSeries P₀ q := by
  obtain ⟨E,d,Y,m,h⟩ := h
  refine ⟨E,d,Y,m,fun i => ?_⟩
  simpa only [step,Module.End.one_apply] using h (move i)

theorem flux_closed {f : ℕ → I → ℂ} (h : f ∈ fluxSeries P₀ q) {v : V}
    (e : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (P₀.eval i v))) :
    ∃ y, q y = v := by
  obtain ⟨E,d,Y,m,h⟩ := h
  letI := d
  let a := LinearMap.pi P₀.eval
  let L := (a.comp q).comp E.subtype
  have conv : Tendsto (fun n => L ⟨Y n,m n⟩) atTop (𝓝 (a v)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [sub_sub_cancel,sub_zero] using (e i).sub (h i)
  haveI := LinearMap.finiteDimensional_range L
  have g : a v ∈ LinearMap.range L :=
    (LinearMap.range L).closed_of_finiteDimensional.mem_of_tendsto conv
      (Eventually.of_forall fun n => ⟨_,rfl⟩)
  obtain ⟨y,r⟩ := g
  exact ⟨y,P₀.detects (congrFun r)⟩

#print axioms XuGap.NativeSchwartz.flux_scale
#print axioms XuGap.NativeSchwartz.flux_transpose
#print axioms XuGap.NativeSchwartz.flux_closed
end XuGap.NativeSchwartz
