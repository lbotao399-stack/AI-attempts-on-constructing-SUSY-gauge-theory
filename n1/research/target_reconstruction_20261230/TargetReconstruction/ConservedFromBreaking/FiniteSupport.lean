import TargetReconstruction.ConservedFromBreaking.Nodes
import TargetReconstruction.TargetCutoffs.Wrapped

namespace TargetReconstruction.Ward
open Paper Filter Metric
open scoped Topology SchwartzMap
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {d : ℝ} {w : Word V} {f : Test}

/-- A small enlargement of the support stays inside the cell and away from the word. -/
theorem supportRoom (hs : Separate d (w ++ [(0,f)])) (hc : Central d f) :
    ∃ δ > 0, IsCompact (cthickening δ (tsupport f)) ∧
      tsupport f ⊆ interior (cthickening δ (tsupport f)) ∧
      ∀ g : Test, tsupport g ⊆ cthickening δ (tsupport f) →
        Central d g ∧ ∀ v : V, Separate d (w ++ [(v,g)]) := by
  obtain ⟨ε, he, hp, ha⟩ := hs
  have hf : IsCompact (tsupport f) := hp (0,f) (by simp)
  have ho : IsOpen {x : Space | ∀ μ, |x μ| < d / 2} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨r, hr, hsub⟩ := hf.exists_cthickening_subset_open ho (fun x hx => hc x hx)
  let δ := min r (ε / 4)
  have hd : 0 < δ := by unfold δ; positivity
  have hk : IsCompact (cthickening δ (tsupport f)) := hf.cthickening
  refine ⟨δ, hd, hk, (self_subset_thickening hd _).trans
    (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening), ?_⟩
  intro g hg
  refine ⟨fun x hx => hsub (cthickening_mono (min_le_left _ _) _ (hg hx)), ?_⟩
  intro v
  obtain ⟨hl, _, hcross⟩ := List.pairwise_append.mp ha
  refine ⟨ε / 2, half_pos he, ?_, List.pairwise_append.mpr ⟨?_, by simp, ?_⟩⟩
  · intro p h
    rcases List.mem_append.mp h with h | h
    · exact hp p (List.mem_append_left _ h)
    · obtain rfl := List.mem_singleton.mp h
      exact hk.of_isClosed_subset (isClosed_tsupport _) hg
  · exact hl.imp fun h x hx y hy m => (half_le_self he.le).trans (h x hx y hy m)
  · intro p h q hq x hx y hy m
    obtain rfl := List.mem_singleton.mp hq
    have hδ : δ < ε / 2 := (min_le_right r (ε / 4)).trans_lt (by linarith)
    obtain ⟨z, hz, hdist⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' (half_pos he) hδ _ (hg hy))
    let u := d • (WithLp.toLp 2 fun i => (m i : ℝ) : Space)
    have he' : ε ≤ ‖x - z - u‖ := hcross p h (0,f) (by simp) x hx z hz m
    rw [dist_eq_norm] at hdist
    rw [show x - z - u = (x - y - u) + (y - z) by abel] at he'
    change ε / 2 ≤ ‖x - y - u‖
    linarith [he'.trans (norm_add_le (x - y - u) (y - z))]

def forward (f : Test) (a : ℝ) (μ : Fin 4) : Test :=
  SchwartzMap.compSubConstCLM ℂ (-(a • EuclideanSpace.single μ 1 : Space)) f

theorem forward_apply (a : ℝ) (μ : Fin 4) (x : Space) :
    forward f a μ x = f (x + a • EuclideanSpace.single μ 1) := by
  simp [forward]

/-- The two parity sums together are unchanged by a seam crossing. -/
theorem stepValue {N : ℕ+} (hd : 0 < d) (hc : Central d f) (μ : Fin 4)
    (ht : Central d (forward f (d / N) μ)) (x : Lattice N) :
    f (position (d / N) (x + unitStep μ)) =
      f (position (d / N) x + (d / N) • EuclideanSpace.single μ 1) := by
  classical
  let g := forward f (d / N) μ
  have h := fun b => wrappedStep N d b μ x g f hd (fun y => (forward_apply _ _ y).symm)
  obtain ⟨h₁,h₂⟩ := wrappedBox N d (x + unitStep μ) f hd hc
  obtain ⟨h₃,h₄⟩ := wrappedBox N d x g hd ht
  rw [← forward_apply, ← h₁, ← h₃, h]
  by_cases hx : AtSeam μ x
  · have e := h false
    rw [h₂, if_pos hx, Bool.not_false] at e
    rw [if_pos hx, Bool.not_true, h₄, e]
  · rw [if_neg hx]

theorem forward_support {a δ : ℝ} (ha : 0 < a) (h : a ≤ δ) (μ : Fin 4) :
    tsupport (forward f a μ) ⊆ cthickening δ (tsupport f) := by
  intro x hx
  let u := a • (EuclideanSpace.single μ 1 : Space)
  rw [show ⇑(forward f a μ) = f ∘ (fun y => y + u) from funext (forward_apply a μ)] at hx
  have hx' : x + u ∈ tsupport f :=
    tsupport_comp_subset_preimage f (f := fun y => y + u) (by fun_prop) hx
  refine mem_cthickening_of_dist_le _ _ _ _ hx' ?_
  simpa [dist_eq_norm, u, norm_smul, PiLp.norm_single, abs_of_pos ha] using h

end
end TargetReconstruction.Ward
