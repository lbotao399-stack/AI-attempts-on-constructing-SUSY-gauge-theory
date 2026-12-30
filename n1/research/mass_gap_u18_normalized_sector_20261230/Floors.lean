import PhysicalSector.Sampling

/-! A uniform lower bound for any compact set of real couplings avoiding
the finitely many zeros of one holomorphic limit. The second cutoff
onset can depend on the period. -/
noncomputable section
open Filter Set Topology MeasureTheory
namespace PhysicalSector

variable {R a b : ℝ} {F : ℕ → ℕ → ℂ → ℂ} {c : ℕ → ℕ}

theorem compact_estimate {g : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (df : DifferentiableOn ℂ f (Metric.ball 0 R))
    (outer : TendstoLocallyUniformlyOn g f atTop (Metric.ball 0 R))
    (inner : ∀ i, TendstoLocallyUniformlyOn (F i) (g i) atTop (Metric.ball 0 R))
    {K : Set ℂ} (sub : K ⊆ Metric.ball 0 R) (hk : IsCompact K) (nz : ∀ z ∈ K, f z ≠ 0) :
    ∃ r > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ z ∈ K, r ≤ ‖F i N z‖ := by
  rcases K.eq_empty_or_nonempty with e | ne
  · subst K; exact ⟨1, one_pos, by simp⟩
  obtain ⟨x, hx, least⟩ := hk.exists_isMinOn ne (df.continuousOn.norm.mono sub)
  have pos : 0 < ‖f x‖ := norm_pos_iff.mpr (nz x hx)
  have eps : 0 < ‖f x‖/3 := by positivity
  have a := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp outer K sub hk
  refine ⟨_, eps, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp a _ eps] with i hi
  have b := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp (inner i) K sub hk
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp b _ eps] with N hn z hz
  have m : ‖f x‖ ≤ ‖f z‖ := least hz
  linarith [hi z hz, hn z hz, dist_triangle (f z) (g i z) (F i N z),
    norm_sub_norm_le (f z) (F i N z), dist_eq_norm (f z) (F i N z)]

def Floors (F : ℕ → ℕ → ℂ → ℂ) (I : Set ℝ) : Prop :=
  ∃ E : Set ℝ, E.Finite ∧ E ⊆ I ∧ ∀ K ⊆ I \ E, IsCompact K →
    ∃ r > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ x ∈ K, r ≤ ‖F i N x‖

theorem samples_compact (hR : 0 < R) (h : Samples R F) (hc : StrictMono c)
    (sub : ∀ x ∈ Icc a b, (x : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    ∃ p r : ℕ → ℕ, StrictMono p ∧ StrictMono r ∧
      Floors (fun i N => F (p i) (c (r N))) (Icc a b) := by
  obtain ⟨p, r, hp, hr, g, f, df, ⟨y, hy, ny⟩, t, s⟩ := repeated_selection hR h hc
  refine ⟨p, r, hp, hr, _, Recon.Family.finite_zeros df sub hy ny, fun x hx => hx.1, ?_⟩
  intro K hk comp
  have m : Complex.ofReal '' K ⊆ Metric.ball (0 : ℂ) R := by
    rintro _ ⟨x, hx, rfl⟩
    exact sub _ (hk hx).1
  have ne : ∀ z ∈ Complex.ofReal '' K, f z ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    exact (hk hx).2 ⟨(hk hx).1, h0⟩
  obtain ⟨d, hd, price⟩ := compact_estimate (F := fun i N => F (p i) (c (r N)))
    df t s m (comp.image Complex.continuous_ofReal) ne
  exact ⟨d, hd, price.mono fun _ hi => hi.mono fun _ hn x hx => hn _ ⟨x, hx, rfl⟩⟩

theorem Floors.ae {I : Set ℝ} (hi : MeasurableSet I) (h : Floors F I) :
    ∀ᵐ (x : ℝ) ∂volume.restrict I, ∃ r > (0 : ℝ), ∀ᶠ i in atTop, ∀ᶠ N in atTop, r ≤ ‖F i N x‖ := by
  obtain ⟨E, fin, _, k⟩ := h
  filter_upwards [ae_restrict_mem hi, fin.countable.ae_not_mem (volume.restrict I)] with x hx ne
  obtain ⟨r, hr, low⟩ := k {x} (singleton_subset_iff.mpr ⟨hx, ne⟩) isCompact_singleton
  exact ⟨r, hr, low.mono fun _ hi => hi.mono fun _ hn => hn x rfl⟩

#print axioms PhysicalSector.compact_estimate
#print axioms PhysicalSector.Floors
#print axioms PhysicalSector.samples_compact
#print axioms PhysicalSector.Floors.ae
end PhysicalSector
