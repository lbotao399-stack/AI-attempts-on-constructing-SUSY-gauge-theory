import ChargeLimit.NeumannCompact

/-! At every boundary point the entire testing segment stays close, even on inactive bonds. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}

lemma time (x : Space I) : Tendsto Prod.fst (approach x) (𝓝 (0:ℝ)) :=
  tendsto_fst.mono_right nhdsWithin_le_nhds

lemma site (x : Space I) : Tendsto Prod.snd (approach x) (𝓝 x) := tendsto_snd

lemma positive (x : Space I) : ∀ᶠ p in approach x, 0 < p.1 :=
  (show Tendsto Prod.fst (approach x) (𝓝[>] (0:ℝ)) from tendsto_fst).eventually
    self_mem_nhdsWithin

lemma move_to (i : I) (x : Space I) :
    Tendsto (fun p : ℝ × Space I => move p.2 p.1 i) (approach x) (𝓝 x) := by
  simpa [move] using (site x).add ((time x).smul (tendsto_const_nhds (x:=axis i)))

lemma segment (i : I) {P : ℝ → Space I → Prop}
    (hp : ∀ᶠ p in approach x, P p.1 p.2) :
    ∀ᶠ p in approach x, ∀ s ∈ Icc 0 p.1, P p.1 (move p.2 s i) := by
  have hu : ∀ᶠ p in approach x, ∀ a ∈ Icc (0:ℝ) 1,
      P p.1 (move p.2 (p.1*a) i) := by
    refine uniform isCompact_Icc fun a _ => ?_
    let l := approach x ×ˢ 𝓝 a
    have hl : Tendsto Prod.fst l (approach x) := tendsto_fst
    have ht := ((time x).comp hl).mul (show Tendsto Prod.snd l (𝓝 a) from tendsto_snd)
    have hw : Tendsto (fun p : (ℝ × Space I) × ℝ =>
        move p.1.2 (p.1.1*p.2) i) l (𝓝 x) := by
      simpa [move,Function.comp_def] using
        ((site x).comp hl).add (ht.smul (tendsto_const_nhds (x:=axis i)))
    exact (((show Tendsto Prod.fst (approach x) (𝓝[>] (0:ℝ))
      from tendsto_fst).comp hl).prodMk hw).eventually hp
  filter_upwards [hu,positive x] with p hb hh
  intro s hs
  have ha := hb (s/p.1) ⟨div_nonneg hs.1 hh.le,(div_le_one hh).mpr hs.2⟩
  rwa [mul_div_cancel₀ _ hh.ne'] at ha

variable [Fintype I]

lemma line_deriv (x : Space I) (i : I) (s : ℝ) :
    HasDerivAt (fun t => move x t i) (axis i) s := by
  simpa [move] using ((hasDerivAt_id' s).smul_const (axis i)).const_add x

end ChargeLimit.Brascamp.Mesh
