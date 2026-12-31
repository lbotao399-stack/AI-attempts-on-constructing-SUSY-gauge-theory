import ChargeLimit.AnchorGrowth

/-! A compactness theorem for arbitrary varying data and trials. No sign, positivity or rate condition is put on the approximating lists. The filter can be a nested limit. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Stability
open Physical GNS Ordered OneField
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u x : Fit}

open Metric
variable {ι : Type} {l : Filter ι} {X : ι → Fit} {B : TestFamily}
  {m : Word → ℂ} {M : ι → Word → ℂ}

lemma cluster {K : Set Fit} (hk : IsCompact K) (hf : ∃ᶠ i in l, X i ∈ K) :
    ∃ u ∈ K, ∃ g : Filter ι, g.NeBot ∧ g ≤ l ∧ Tendsto X g (𝓝 u) := by
  obtain ⟨u,hu,ha⟩ := hk.exists_mapClusterPt_of_frequently hf
  refine ⟨u,hu,l ⊓ comap X (𝓝 u),?_,inf_le_left,tendsto_iff_comap.mpr inf_le_right⟩
  apply inf_neBot_iff.mpr
  intro s hs t ht
  obtain ⟨c,hc,h⟩ := mem_comap.mp ht
  obtain ⟨i,hi,he⟩ := frequently_iff.mp (mapClusterPt_iff_frequently.mp ha c hc) hs
  exact ⟨i,hi,h he⟩

lemma unit_cluster [l.NeBot] (hx : Tendsto (fun i => ‖X i‖) l atTop) :
    ∃ u : Fit, u ≠ 0 ∧ ∃ g : Filter ι, g.NeBot ∧ g ≤ l ∧
      Tendsto (fun i => Escape.unit (X i)) g (𝓝 u) := by
  have hf : ∃ᶠ i in l, Escape.unit (X i) ∈ sphere (0:Fit) 1 := by
    apply Eventually.frequently
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hi
    rw [mem_sphere_zero_iff_norm,Escape.unit,Escape.scale,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hi.ne']
  obtain ⟨u,hu,h⟩ := cluster (isCompact_sphere _ _) hf
  exact ⟨u,fun he => by simp [he] at hu,h⟩

namespace Port
variable (p : Port B)

lemma limit_at_infty [l.NeBot] (hm : Screen.Wordwise l M m)
    (he : ∀ j, Tendsto (fun i => atFit (M i) (p.probe j) (X i)) l (𝓝 0))
    (hx : Tendsto (fun i => ‖X i‖) l atTop)
    (hu : Tendsto (fun i => Escape.unit (X i)) l (𝓝 u)) : p.Hom m u := by
  have ht : Tendsto (fun i => (Escape.scale (X i) : ℂ)) l (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def,Escape.scale] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hx)
  intro j
  have hc := moving hm (tendsto_const_nhds (x:=(0:Fit))) (p.probe j)
  have hf := (moving hm hu (p.probe j)).sub hc
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique hf ?_
  simp only [Escape.unit,p.dilation]
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using (ht.pow 2).mul ((he j).sub hc)

theorem compact [l.NeBot] (hn : ∀ u, p.Hom m u → u = 0) (hm : Screen.Wordwise l M m)
    (he : ∀ j, Tendsto (fun i => atFit (M i) (p.probe j) (X i)) l (𝓝 0)) :
    ∃ u : Fit, p.Solves m u ∧ ∃ g : Filter ι, g.NeBot ∧ g ≤ l ∧ Tendsto X g (𝓝 u) := by
  by_cases hx : Tendsto (fun i => ‖X i‖) l atTop
  · obtain ⟨u,hu,g,_,hg,ht⟩ := unit_cluster hx
    exact (hu (hn _ (p.limit_at_infty (fun b => (hm b).mono_left hg)
      (fun j => (he j).mono_left hg) (hx.mono_left hg) ht))).elim
  rw [Filter.tendsto_atTop] at hx
  obtain ⟨b,hb⟩ := not_forall.mp hx
  have hf : ∃ᶠ i in l, X i ∈ closedBall (0:Fit) b := by
    intro hr
    apply hb
    filter_upwards [hr] with i hi
    rw [mem_closedBall_zero_iff,not_le] at hi
    exact hi.le
  obtain ⟨u,_,g,hg,hd,ht⟩ := cluster (isCompact_closedBall _ _) hf
  exact ⟨u,fun j => tendsto_nhds_unique (moving (fun v => (hm v).mono_left hd) ht (p.probe j))
    ((he j).mono_left hd),g,hg,hd,ht⟩

end Port

end ChargeLimit.Stability
