import LineClustering

/-!
# Reduction to normalized directions near the sphere
-/
noncomputable section
open Filter Topology TopologicalSpace Metric
namespace XuGap

theorem escaping_directions {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] [TopologicalSpace Y] {f : E → Y} {z : Y}
    (path : ∀ {l : Filter E} {r : E → ℝ} {d : E → E} {q : E},
      Tendsto r l atTop → Tendsto d l (𝓝 q) → q ≠ 0 →
      Tendsto (fun x => f (r x • d x)) l (𝓝 z)) :
    Tendsto f (cocompact E) (𝓝 z) := by
  by_contra e
  obtain ⟨s,hs,hbad⟩ := not_tendsto_iff_exists_frequently_nmem.mp e
  let g := cocompact E ⊓ 𝓟 {x | f x ∉ s}
  haveI : NeBot g := frequently_mem_iff_neBot.mp hbad
  have hr : Tendsto (fun x : E => ‖x‖) g atTop :=
    tendsto_norm_cocompact_atTop.mono_left inf_le_left
  let d (x : E) := ‖x‖⁻¹ • x
  have sphere_mem : ∀ᶠ x in g, d x ∈ sphere (0:E) 1 := by
    filter_upwards [hr.eventually (eventually_gt_atTop (0:ℝ))] with x hx
    simp only [mem_sphere, dist_zero_right,d,norm_smul,Real.norm_eq_abs, abs_inv,
      abs_norm,inv_mul_cancel₀ hx.ne']
  obtain ⟨q,hq,hc⟩ := (isCompact_sphere (0:E) 1).exists_mapClusterPt_of_frequently
    sphere_mem.frequently
  have hq0 : q ≠ 0 := by
    intro he
    simp [he] at hq
  let l := comap d (𝓝 q) ⊓ g
  haveI : NeBot l := neBot_inf_comap_iff_map'.mpr hc
  have hd : Tendsto d l (𝓝 q) := tendsto_comap.mono_left inf_le_left
  have hr' := hr.mono_left (show l ≤ g from inf_le_right)
  have hf : Tendsto f l (𝓝 z) := by
    refine (path hr' hd hq0).congr' ?_
    filter_upwards [hr'.eventually (eventually_gt_atTop (0:ℝ))] with x hx
    rw [show ‖x‖ • d x = x from smul_inv_smul₀ hx.ne' x]
  have fail : ∀ᶠ x in l, f x ∉ s :=
    eventually_mem_set.mpr (show {x | f x ∉ s} ∈ l from
      (show l ≤ 𝓟 {x | f x ∉ s} from inf_le_right.trans inf_le_right)
        (mem_principal_self _))
  obtain ⟨x,hx,hx'⟩ := (fail.and (hf.eventually (eventually_mem_set.mpr hs))).exists
  exact hx hx'

#print axioms XuGap.escaping_directions
end XuGap
