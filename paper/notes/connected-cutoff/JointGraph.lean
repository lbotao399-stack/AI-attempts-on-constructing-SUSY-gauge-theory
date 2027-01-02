import MomentumCore

namespace Paper.IsWightman
open Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section
variable {T : QuantumTheory}

private def injectMomentum (μ : Fin 4) : T.H →L[ℂ] T.H × (Fin 4 → T.H) :=
  (ContinuousLinearMap.inr ℂ T.H (Fin 4 → T.H)).comp
    (ContinuousLinearMap.single ℂ (fun _ => T.H) μ)

variable (hw : IsWightman T)
include hw

theorem graph_insert {μ : Fin 4} {s : Finset (Fin 4)} (hμ : μ ∉ s) (x : T.domain) :
    hw.partialGraph (insert μ s) x = injectMomentum (T:=T) μ (hw.momentumMap μ x) +
      hw.partialGraph s x := by
  refine Prod.ext (zero_add _).symm (funext fun ν => ?_)
  change (if ν ∈ insert μ s then hw.momentumMap ν x else 0) =
    Pi.single (M:=fun _ : Fin 4 => T.H) μ (hw.momentumMap μ x) ν + if ν ∈ s then hw.momentumMap ν x else 0
  by_cases h : ν = μ
  · subst ν; simp [hμ]
  · simp [h]

omit hw in
private theorem graph_seq {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {E : Submodule ℂ T.domain} {L : T.domain →ₗ[ℂ] G} {x : T.domain}
    (hx : L x ∈ (E.map L).topologicalClosure) :
    ∃ f : ℕ → T.domain, (∀ n, f n ∈ E) ∧ Tendsto (fun n => L (f n)) atTop (𝓝 (L x)) := by
  obtain ⟨u,hu,htu⟩ := mem_closure_iff_seq_limit.mp
    (show L x ∈ closure (↑(E.map L) : Set G) from hx)
  choose f hf he using fun n => (Submodule.mem_map.mp (hu n))
  exact ⟨f,hf,(funext he).symm ▸ htu⟩

/-- Quotient by the closed graph over E. Derivatives of the translated
approximants in the new slot become the negatives of all the old slots.
Their convergence is uniform on the whole real line by unitarity. -/
theorem graph_dense (E : Submodule ℂ T.domain)
    (hd : Dense (↑(E.map T.domain.subtype) : Set T.H))
    (ht : ∀ a x, x ∈ E → hw.translate a x ∈ E)
    (x : T.domain) (s : Finset (Fin 4)) :
    hw.partialGraph s x ∈ (E.map (hw.partialGraph s)).topologicalClosure := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨f,hf,hu⟩ := graph_seq (T:=T) (E:=E) (L:=T.domain.subtype) (x:=x) (hd _)
    apply mem_closure_iff_seq_limit.mpr
    refine ⟨fun n => hw.partialGraph ∅ (f n),fun n => ⟨f n,hf n,rfl⟩,?_⟩
    refine Tendsto.prodMk_nhds hu ?_
    simpa only [partialGraph,LinearMap.coe_mk,AddHom.coe_mk,Finset.notMem_empty,if_false]
      using (tendsto_const_nhds (x:=(fun _ : Fin 4 => (0:T.H))) (f:=atTop (α:=ℕ)))
  | @insert μ s hμ ih =>
    obtain ⟨f,hf,hu⟩ := graph_seq (T:=T) (E:=E) (L:=hw.partialGraph s) (x:=x) ih
    let K := (E.map (hw.partialGraph (insert μ s))).topologicalClosure
    letI : IsClosed (K : Set (T.H × (Fin 4 → T.H))) :=
      Submodule.isClosed_topologicalClosure _
    let L := K.mkQL
    let M := (L.comp (injectMomentum (T:=T) μ)).restrictScalars ℝ
    let a (t : ℝ) := t • (EuclideanSpace.single μ 1 : Space)
    let F (y : T.domain) (t : ℝ) := M (-Complex.I • T.poincare (a t) 1 y)
    let G (y : T.domain) (t : ℝ) := -L (hw.partialGraph s (hw.translate (a t) y))
    have hder (y : T.domain) (t : ℝ) :
        HasDerivAt (F y) (M (hw.momentumMap μ (hw.translate (a t) y))) t :=
      M.hasFDerivAt.comp_hasDerivAt t (hw.trajectory_deriv μ y t)
    have h₁ (n : ℕ) (t : ℝ) : HasDerivAt (F (f n)) (G (f n) t) t := by
      have hzero : L (hw.partialGraph (insert μ s) (hw.translate (a t) (f n))) = 0 :=
        (Submodule.Quotient.mk_eq_zero K).mpr
          (Submodule.le_topologicalClosure _ ⟨_,ht _ _ (hf n),rfl⟩)
      rw [hw.graph_insert hμ,map_add] at hzero
      have he : M (hw.momentumMap μ (hw.translate (a t) (f n))) = G (f n) t :=
        eq_neg_of_add_eq_zero_left hzero
      rw [← he]
      exact hder _ _
    have h₂ : TendstoUniformly (fun n => G (f n)) (G x) atTop := by
      have hU : TendstoUniformly (fun n t => hw.partialGraph s (hw.translate (a t) (f n)))
          (fun t => hw.partialGraph s (hw.translate (a t) x)) atTop := by
        apply Metric.tendstoUniformly_iff.mpr
        intro ε hε
        filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn t
        rw [hw.graph_dist,dist_comm]
        exact hn
      exact (-L).uniformContinuous.comp_tendstoUniformly hU
    have h₃ (t : ℝ) : Tendsto (fun n => F (f n) t) atTop (𝓝 (F x t)) :=
      (M.continuous.tendsto _).comp
        (((T.poincare (a t) 1).continuous.tendsto _ |>.comp hu.fst_nhds).const_smul (-Complex.I))
    have hlim := hasDerivAt_of_tendstoUniformly h₂ (Eventually.of_forall h₁) h₃ 0
    have he := (hder x 0).unique hlim
    simp only [G,a,zero_smul,hw.translate_zero] at he
    apply (Submodule.Quotient.mk_eq_zero K).mp
    change L (hw.partialGraph (insert μ s) x) = 0
    rw [hw.graph_insert hμ,map_add]
    exact eq_neg_iff_add_eq_zero.mp he

theorem momentum_core (E : Submodule ℂ T.domain)
    (hd : Dense (↑(E.map T.domain.subtype) : Set T.H))
    (ht : ∀ a x, x ∈ E → hw.translate a x ∈ E)
    (x : T.domain) :
    ∃ f : ℕ → T.domain, (∀ n, f n ∈ E) ∧
      Tendsto (fun n => (f n:T.H)) atTop (𝓝 (x:T.H)) ∧
      ∀ μ, Tendsto (fun n => T.momentum μ (f n)) atTop (𝓝 (T.momentum μ x)) := by
  obtain ⟨f,hf,hu⟩ := graph_seq (T:=T) (E:=E) (L:=hw.partialGraph Finset.univ) (x:=x)
    (hw.graph_dense E hd ht x _)
  refine ⟨f,hf,hu.fst_nhds,fun μ => ?_⟩
  have h := tendsto_pi_nhds.mp hu.snd_nhds μ
  simp only [partialGraph,LinearMap.coe_mk,AddHom.coe_mk,Finset.mem_univ,if_true] at h
  exact h

end
end Paper.IsWightman
