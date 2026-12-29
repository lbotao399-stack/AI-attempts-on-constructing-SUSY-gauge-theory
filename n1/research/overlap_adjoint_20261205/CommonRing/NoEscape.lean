import CommonRing.MovingSeparation

/-! A finite-dimensional space of readings with no nonzero nonnegative element cannot be eventually positive on each fixed test. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1600000

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nonempty I]

theorem no_escape (L : I → E →ₗ[ℝ] ℝ)
    (noCone : ∀ x, (∀ i, 0 ≤ L i x) → ∀ i, L i x = 0) (x : ℝ → E)
    (pos : ∀ i, ∀ᶠ t in atTop, 0 < L i (x t)) : False := by
  let K := ⨅ i, LinearMap.ker (L i)
  obtain ⟨W,hw⟩ := K.exists_isCompl
  have lift (t : ℝ) : ∃ w : W, ∀ i, L i w = L i (x t) := by
    have hx : x t ∈ K ⊔ W := by rw [hw.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨b,hb⟩,fun i => ?_⟩
    have hz : L i a = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp ha i)
    rw [← hab,map_add,hz,zero_add]
  choose w h using lift
  let z (t : ℝ) : W := ‖w t‖⁻¹ • w t
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have hz : ∀ᶠ t in atTop, z t ∈ Metric.sphere (0:W) 1 := by
    filter_upwards [pos i] with t ht
    have he : w t ≠ 0 := by
      intro h0
      rw [← h t i,h0,Submodule.coe_zero,map_zero] at ht
      exact lt_irrefl _ ht
    rw [Metric.mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) he
  letI := FiniteDimensional.proper ℝ W
  obtain ⟨u,hu,hc⟩ := (isCompact_sphere (0:W) 1).exists_mapClusterPt_of_frequently hz.frequently
  let r := comap z (𝓝 u) ⊓ atTop
  haveI : r.NeBot := neBot_inf_comap_iff_map'.mpr hc.clusterPt.neBot
  have hl : Tendsto z r (𝓝 u) := tendsto_iff_comap.mpr inf_le_left
  have hp (j) : 0 ≤ L j u := by
    have ht := (((L j).comp W.subtype).continuous_of_finiteDimensional.tendsto _).comp hl
    apply ge_of_tendsto ht
    filter_upwards [(pos j).filter_mono (show r ≤ atTop from inf_le_right)] with t ht
    change 0 ≤ L j ((z t).val)
    simp only [z,Submodule.coe_smul_of_tower,map_smul,smul_eq_mul,h]
    exact mul_nonneg (by positivity) ht.le
  have hk : (u:E) ∈ K := (Submodule.mem_iInf _).mpr fun j => LinearMap.mem_ker.mpr (noCone u hp j)
  have he : u = 0 := by
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hw.disjoint (u:E) hk u.property)
  simp [he,Metric.mem_sphere] at hu

#print axioms XuGap.NativeSchwartz.no_escape
end XuGap.NativeSchwartz
