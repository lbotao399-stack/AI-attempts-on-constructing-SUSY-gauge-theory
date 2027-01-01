import ChargeLimit.NeumannProduct

/-! Differentiation under a cube integral using only joint continuity of the data on compact sets. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

lemma finite_domain (I : Type) [Fintype I] (hr : 0 < r) : volume (domain I r) ≠ ⊤ :=
  (measure_mono (radius hr) |>.trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

theorem compact_derivative {s : Set ℝ} {t : ℝ} (hr : 0 < r) (hs : s ∈ 𝓝 t) (hc : IsCompact s)
    (hf : ∀ u ∈ s, ∀ x ∈ closedBall 0 r, ContinuousAt (F u) x)
    (hg : ∀ p ∈ s ×ˢ closedBall (0 : Space I) r, ContinuousAt (Function.uncurry G) p)
    (hd : ∀ u ∈ s, ∀ x ∈ closedBall 0 r, HasDerivAt (fun v => F v x) (G u x) u) :
    HasDerivAt (fun v => ∫ x in domain I r, F v x) (∫ x in domain I r, G t x) t := by
  obtain ⟨C,hC⟩ := (hc.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
    (continuousOn_of_forall_continuousAt hg)
  have ht := mem_of_mem_nhds hs
  have he := ae_restrict_mem (μ:=volume) (measurable_domain I r)
  have hi : IntegrableOn (G t) (domain I r) := (fixed (f:=G t) (r:=r) (fun x hx =>
    (hg (t,x) ⟨ht,hx⟩).comp (continuousAt_const.prodMk_nhds continuousAt_id))).integrable hr
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (domain I r))
    (F:=F) (F':=G) (bound:=fun _ => C) hs ?_
    ((fixed (hf _ ht)).integrable hr) hi.aestronglyMeasurable ?_
    (integrableOn_const (finite_domain I hr)) ?_).2
  · exact Eventually.mono hs fun u hu => ((fixed (hf _ hu)).integrable hr).aestronglyMeasurable
  · exact he.mono fun x hx u hu => hC (u,x) ⟨hu,radius hr hx⟩
  exact he.mono fun x hx u hu => hd _ hu x (radius hr hx)

end ChargeLimit.Brascamp.Mesh
