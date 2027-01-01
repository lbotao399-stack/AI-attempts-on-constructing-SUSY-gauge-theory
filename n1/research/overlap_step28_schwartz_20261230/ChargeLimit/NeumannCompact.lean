import ChargeLimit.NeumannCover

/-! Compact uniformization of moving sampling rules. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

lemma uniform {Z Y : Type} [TopologicalSpace Y] {l : Filter Z} {K : Set Y}
    (hK : IsCompact K) {P : Z → Y → Prop}
    (h : ∀ y ∈ K, ∀ᶠ p in l ×ˢ 𝓝 y, P p.1 p.2) : ∀ᶠ z in l, ∀ y ∈ K, P z y := by
  obtain ⟨U,hU,V,hV,hsub⟩ := Filter.mem_prod_iff.mp
    (hK.mem_prod_nhdsSet_of_forall (l:=l) (s:={p : Z × Y | P p.1 p.2}) h)
  exact mem_of_superset hU fun z hz y hy => hsub (a:=(z,y)) ⟨hz,subset_of_mem_nhdsSet hV hy⟩

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}

def approach (x : Space I) := 𝓝[>] (0:ℝ) ×ˢ 𝓝 x

structure Jet (r : ℝ) (F : ℝ → Space I → ℝ) (f : Space I → ℝ) : Prop where
  cont : ∀ x ∈ closedBall 0 r, ContinuousAt f x
  along : ∀ x ∈ closedBall 0 r,
    Tendsto (fun p : ℝ × Space I => F p.1 p.2) (approach x) (𝓝 (f x))

lemma going (hr : 0 < r) : Tendsto (width r) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨shrinking r, Eventually.of_forall (width_pos hr)⟩

lemma Jet.near (hf : Jet r F f) (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : Key I n, ∀ x ∈ tile r k,
      dist (F (width r n) (point r k)) (f x) < ε := by
  have hk := isCompact_closedBall (0 : Space I) r
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall (0:Space I) r, dist (F h z) (f z) < ε/2 := by
    refine uniform hk fun x hx => ?_
    have hg := (hf.along x hx).dist ((hf.cont x hx).tendsto.comp
      (show Tendsto Prod.snd (approach x) (𝓝 x) from tendsto_snd))
    exact hg.eventually (gt_mem_nhds (by rw [dist_self]; positivity))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous (continuousOn_of_forall_continuousAt hf.cont))
    (ε/2) (by positivity)
  filter_upwards [(going hr).eventually hu,(shrinking r).eventually (gt_mem_nhds hδ)] with n hn hw
  intro k x hx
  have hp := radius hr (inside hr k (belongs hr k))
  have hy := hd _ hp _ (radius hr (inside hr k hx)) (by rw [dist_comm]; exact (close hr hx).trans_lt hw)
  exact (dist_triangle _ (f (point r k)) _).trans_lt (by linarith only [hn _ hp,hy])

end ChargeLimit.Brascamp.Mesh
