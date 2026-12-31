import ChargeLimit.FacePatch

/-! Extend the real equality on the common face to every point of
an overlapping pair of Euclidean time charts. -/
noncomputable section
open Paper Complex Filter Set
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered
variable {k : ℕ} {p x y : Points k} {j : Fin k} {U : Set (ComplexPoints k)}
  {F G : ComplexPoints k → ℂ}

lemma bridge_identity (ho : IsOpen U) (hf : DifferentiableOn ℂ F U)
    (hg : DifferentiableOn ℂ G U) (hp : tied j 1 0 x = euclidean p)
    (hs : MapsTo (bridge p y) (segment ℝ 0 I) U)
    (he : ∀ᶠ s in 𝓝 (0:ℝ), F (tied j 1 0 (across x p y s)) =
      G (tied j 1 0 (across x p y s))) : F (euclidean y) = G (euclidean y) := by
  have hd {A : ComplexPoints k → ℂ} (ha : DifferentiableOn ℂ A U) :
      AnalyticOnNhd ℂ (A ∘ bridge p y) (segment ℝ 0 I) :=
    fun _ hz => (ha.comp (bridge_diff p y).differentiableOn (mapsTo_preimage _ _)).analyticOnNhd
      (ho.preimage (bridge_diff p y).continuous) _ (hs hz)
  have hh : ∃ᶠ s in 𝓝[≠] (0:ℂ), (F ∘ bridge p y) s = (G ∘ bridge p y) s := by
    apply nodal.frequently
    apply Eventually.frequently
    filter_upwards [(node_tendsto.mono_right nhdsWithin_le_nhds).eventually he] with n hn
    simp only [Function.comp_apply,bridge_real hp,hn]
  have hu := (hd hf).eqOn_of_preconnected_of_frequently_eq (hd hg)
    (convex_segment _ _).isPreconnected (left_mem_segment ℝ 0 I) hh (right_mem_segment ℝ 0 I)
  simpa only [Function.comp_apply,bridge_end] using hu

lemma across_near (hp : ∀ᶠ v in 𝓝 x, F (tied j 1 0 v) = G (tied j 1 0 v)) (p : Points k) :
    ∀ᶠ y in 𝓝 p, ∀ᶠ s in 𝓝 (0:ℝ), F (tied j 1 0 (across x p y s)) =
      G (tied j 1 0 (across x p y s)) := by
  have he : across x p p 0 = x := by ext; simp [across]
  have ht : Tendsto (fun q : ℝ × Points k => across x p q.2 q.1) (𝓝 (0,p)) (𝓝 x) := by
    simpa only [he] using (across_continuous x p).tendsto (0,p)
  obtain ⟨s,hs,t,ht',h⟩ := mem_nhds_prod_iff.mp (ht.eventually hp)
  filter_upwards [ht'] with y hy
  filter_upwards [hs] with u hu
  exact h (show (u,y) ∈ s ×ˢ t from ⟨hu,hy⟩)

theorem face_identity (ho : IsOpen U) (hc : Chords U) (hf : DifferentiableOn ℂ F U)
    (hg : DifferentiableOn ℂ G U) (hp : tied j 1 0 x = euclidean p) (hx : tied j 1 0 x ∈ U)
    (he : ∀ᶠ v in 𝓝 x, F (tied j 1 0 v) = G (tied j 1 0 v)) (hy : euclidean y ∈ U) :
    F (euclidean y) = G (euclidean y) := by
  rw [hp] at hx
  refine chord_identity ho hc hf hg hx ?_ hy
  filter_upwards [bridge_near ho hx,across_near he p] with v h1 h2
  exact bridge_identity ho hf hg hp h1 h2

end ChargeLimit.Rotation
