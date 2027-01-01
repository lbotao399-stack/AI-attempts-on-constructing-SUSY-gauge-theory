import ChargeLimit.NeumannForm

/-! Preservation of strict weighted convexity simultaneously at all sites and on all directions. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

lemma test {α : Type} {l : Filter α} {H : α → ℝ} {Z W : α → Space I}
    (hh : Tendsto H l (𝓝[>] 0)) (hz : Tendsto Z l (𝓝 x)) (hw : Tendsto W l (𝓝 v))
    (hd : ContDiffAt ℝ 2 V x) (hs : Strong r κ m V) (hx : x ∈ closedBall 0 r) (hv : v ≠ 0) :
    ∀ᶠ a in l, κ * size m V (H a) (Z a) (W a) ≤ flux m V (H a) (Z a) (W a) := by
  have hw' (i : I) : Tendsto (fun a => W a i) l (𝓝 (v i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hw
  have ha (i : I) := (rate_to i hd.continuousAt).comp (hh.prodMk hz)
  have hm : Tendsto (fun a => size m V (H a) (Z a) (W a)) l (𝓝 (∑ i, m i * (v i)^2)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    simpa only [one_mul,Function.comp_def] using
      ((ha i).mul ((hw' i).pow 2)).const_mul (m i)
  have hf : Tendsto (fun a => flux m V (H a) (Z a) (W a)) l (𝓝 (hess V x (m * v) v)) := by
    rw [← expand]
    refine tendsto_finsetSum _ fun i _ => ?_
    have hb : Tendsto (fun a => ∑ j, bend V i j (H a) (Z a) * W a j)
        l (𝓝 (∑ j, hess V x (axis i) (axis j) * v j)) :=
      tendsto_finsetSum _ fun j _ => ((bend_to i j hd).comp (hh.prodMk hz)).mul (hw' j)
    simpa only [one_mul,Function.comp_def] using
      (((ha i).mul (hw' i)).mul hb).const_mul (m i)
  exact ((hm.const_mul κ).eventually_lt hf
    (hs _ hx _ hv)).mono fun _ h => h.le

theorem Strong.fine (hs : Strong r κ m V)
    (hd : ∀ x ∈ closedBall 0 r, ContDiffAt ℝ 2 V x) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ closedBall 0 r, ∀ v,
      κ * size m V h x v ≤ flux m V h x v := by
  have ht : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ p ∈ closedBall (0 : Space I) r ×ˢ sphere (0 : Space I) 1,
      κ * size m V h p.1 p.2 ≤ flux m V h p.1 p.2 := by
    refine uniform ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)) ?_
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    have hn : v ≠ 0 := by
      rw [mem_sphere,dist_zero_right] at hv
      exact norm_ne_zero_iff.mp (hv.symm ▸ one_ne_zero)
    exact test tendsto_fst (continuousAt_fst.tendsto.comp tendsto_snd)
      (continuousAt_snd.tendsto.comp tendsto_snd) (hd x hx) hs hx hn
  filter_upwards [ht] with h he
  intro x hx v
  by_cases hv : v = 0
  · simp [hv,size,flux]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hh := he (x,‖v‖⁻¹ • v) ⟨hx,by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']⟩
  dsimp only at hh
  rw [size_smul,flux_smul,mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end ChargeLimit.Brascamp.Mesh
