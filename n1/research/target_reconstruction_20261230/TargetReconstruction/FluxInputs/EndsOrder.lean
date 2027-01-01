import TargetReconstruction.FluxInputs.Nodes
import TargetReconstruction.WardInputs.RealTube

namespace TargetReconstruction.Flux.Ends
open Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {G : Points V} {k : ℕ} {D : Module.End ℂ V}

/-- The boundary value of the sum is the expectation of the variation. -/
theorem ordered (W : Wightman o T) (C : Continues T G) (H : Ward.Vanishes o T D)
    (u : Fin k → V) (y : Fin k → Space) (hy : StrictAnti fun i => y i 3) :
    ∑ i, G k y (hit o D i u) = 0 := by
  let F := fun z => ∑ i, T.continued (hit o D i u) z
  have d : DifferentiableOn ℂ F (tube k) := DifferentiableOn.fun_sum fun i _ => W.analytic _
  suffices F (euclidean y) = 0 by
    simpa only [F, C k _ y (fun _ _ h => hy h)] using this
  refine Wick.tube_zero d (fun f _ => ?_) _ (Deriv.euclidean_tube fun _ _ h => hy h)
  have lim := tendsto_finsetSum Finset.univ fun i _ => (W.boundary (hit o D i u) f).2
  have h := H (List.ofFn fun i => (u i, f i)) ⟨_,W.vacuum_mem⟩ rfl
  rw [Ward.Real.vary_sum o D u f, Submodule.coe_sum, inner_sum] at h
  rw [← h]
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_finsetSum _ fun i _ => (W.boundary (hit o D i u) f).1 ε hε]
  simp only [F, Finset.mul_sum]

/-- Strictly decreasing times approximate weakly decreasing ones. -/
theorem weakOrder (E : Euclidean o G) (W : Wightman o T) (C : Continues T G)
    (H : Ward.Vanishes o T D) (u : Fin k → V) (y : Fin k → Space)
    (hy : Injective y) (ha : Antitone fun i => y i 3) :
    ∑ i, G k y (hit o D i u) = 0 := by
  let p := fun t : ℝ => y + t • Wick.dir k
  have anti (t : ℝ) (ht : 0 < t) : StrictAnti fun i => p t i 3 := by
    intro i j hij
    have c : (i.val : ℝ) < j.val := by exact_mod_cast hij
    simp [p, Wick.dir]
    nlinarith [ha hij.le]
  have lim : Tendsto p (𝓝[>] 0) (𝓝[{x | Injective x}] y) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have cp : Continuous p := by unfold p; fun_prop
      simpa [p] using (cp.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun i j e => (anti t ht).injective (congrArg (fun z : Space => z 3) e)
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun i _ =>
    ((E.smooth k (hit o D i u)).continuousOn y hy).tendsto.comp lim) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (ordered W C H u _ (anti t ht)).symm

/-- An adjacent inversion strictly increases the weighted time sum before sorting. -/
theorem inversion (y : Fin k → Space) (i j : Fin k) (ij : i < j) (lt : y i 3 < y j 3) :
    ∑ n, (n.val : ℝ) * (y ∘ Equiv.swap i j) n 3 < ∑ n, (n.val : ℝ) * y n 3 := by
  have h : (i.val : ℝ) < j.val := by exact_mod_cast ij
  rw [← sub_pos, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ ({i,j} : Finset (Fin k))) (by
    intro n _ hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [Equiv.swap_apply_of_ne_of_ne hn.1 hn.2])]
  simp [ij.ne]
  nlinarith

/-- A minimal bad ordering cannot contain an adjacent inversion. -/
theorem sort (y : Fin k → Space) (P : (Fin k → Space) → Prop) (hy : Injective y)
    (base : ∀ x : Fin k → Space, Injective x → Antitone (fun i => x i 3) → P x)
    (step : ∀ x : Fin k → Space, Injective x → ∀ i j : Fin k, i.val + 1 = j.val → P (x ∘ Equiv.swap i j) → P x) :
    P y := by
  classical
  by_contra bad
  let s := Finset.univ.filter fun σ : Equiv.Perm (Fin k) => ¬ P (y ∘ σ)
  have ne : s.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩⟩
  obtain ⟨σ,hσ,m⟩ := Finset.exists_min_image s (fun σ => ∑ i, (i.val : ℝ) * y (σ i) 3) ne
  have b := (Finset.mem_filter.mp hσ).2
  have inj := hy.comp σ.injective
  apply b
  refine base _ inj ?_
  cases k with
  | zero => exact fun i => Fin.elim0 i
  | succ k =>
    rw [Fin.antitone_iff_succ_le]
    intro i
    by_contra! lt
    exact (inversion (y ∘ σ) i.castSucc i.succ Fin.castSucc_lt_succ lt).not_ge
      (m (σ * Equiv.swap i.castSucc i.succ) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h => b (step _ inj i.castSucc i.succ rfl h)⟩))

end
end TargetReconstruction.Flux.Ends
