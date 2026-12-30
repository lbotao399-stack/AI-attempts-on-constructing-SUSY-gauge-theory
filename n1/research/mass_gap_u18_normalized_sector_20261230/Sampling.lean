import Recon.Proof.Montel
import Recon.Proof.LimitMoment

/-! A fixed physical torus. Only one successful measurement in the
inner disk is needed per lattice, and only on cofinally many rows.
The outer disk and both numerical bounds are independent of the indices. -/
noncomputable section
open Filter Set Topology
namespace PhysicalSector

def Sample (R B b : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 R) ∧
  (∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ B) ∧
  ∃ z ∈ Metric.closedBall (0 : ℂ) (R/2), b ≤ ‖f z‖

def Samples (R : ℝ) (F : ℕ → ℕ → ℂ → ℂ) : Prop :=
  ∃ B b : ℝ, 0 < b ∧ ∃ᶠ i in atTop, ∀ᶠ N in atTop, Sample R B b (F i N)

variable {R B b : ℝ} {F : ℕ → ℕ → ℂ → ℂ} {c : ℕ → ℕ}

/-- Compare Recon.FamLim.moving. Here even a complex sample is allowed. -/
theorem keep_sample (hR : 0 < R) {G : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : ∀ j, Sample R B b (G j))
    (df : DifferentiableOn ℂ f (Metric.ball 0 R))
    (t : TendstoLocallyUniformlyOn G f atTop (Metric.ball 0 R)) :
    Sample R B b f := by
  refine ⟨df, fun z hz => le_of_tendsto' (t.tendsto_at hz).norm (fun j => (h j).2.1 z hz), ?_⟩
  choose s hs a using fun j => (h j).2.2
  let u := hyperfilter ℕ
  obtain ⟨y, hy, ty⟩ := (isCompact_closedBall (0 : ℂ) (R/2)).ultrafilter_le_nhds'
    (u.map s) (Eventually.of_forall hs : ∀ᶠ j in (u : Filter ℕ), s j ∈ Metric.closedBall (0 : ℂ) (R/2))
  have sub : Metric.closedBall (0 : ℂ) (R/2) ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball (half_lt_self hR)
  have small : TendstoLocallyUniformlyOn G f (u : Filter ℕ) (Metric.ball 0 R) := by
    intro v hv x hx
    obtain ⟨l, hl, l'⟩ := t v hv x hx
    exact ⟨l, hl, l'.filter_mono Nat.hyperfilter_le_atTop⟩
  have m : Tendsto s (u : Filter ℕ) (𝓝[Metric.ball 0 R] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨ty, Eventually.of_forall fun j => sub (hs j)⟩
  exact ⟨y, hy, ge_of_tendsto' (small.tendsto_comp (df.continuousOn y (sub hy)) (sub hy) m).norm a⟩

/-- The cutoff c may already have been selected by the vacuum problem.
The returned cutoff is c ∘ r and is still common to all real couplings. -/
theorem repeated_selection (hR : 0 < R) (h : Samples R F) (hc : StrictMono c) :
    ∃ p r : ℕ → ℕ, StrictMono p ∧ StrictMono r ∧ ∃ (g : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 R) ∧ (∃ y ∈ Metric.ball (0 : ℂ) R, f y ≠ 0) ∧
      TendstoLocallyUniformlyOn g f atTop (Metric.ball 0 R) ∧
      ∀ i, TendstoLocallyUniformlyOn (fun N => F (p i) (c (r N))) (g i) atTop (Metric.ball 0 R) := by
  obtain ⟨B, b, hb, rows⟩ := h
  obtain ⟨s, hs, good⟩ := extraction_of_frequently_atTop rows
  choose k hk using fun i => eventually_atTop.1 (hc.tendsto_atTop.eventually (good i))
  let G := fun i j => F (s i) (c (max (k i) j))
  have u (i j) : Sample R B b (G i j) := hk i _ (le_max_left _ _)
  obtain ⟨r, hr, v, hv⟩ := Recon.Family.montel R G (fun _ => B) hR
    fun i j => ⟨(u i j).1, (u i j).2.1⟩
  have a (i) : Sample R B b (v i) :=
    keep_sample hR (fun j => u i (r j)) (hv i).1 (hv i).2
  obtain ⟨q, hq, w, hw⟩ := Recon.Family.montel R (fun _ => v) (fun _ => B) hR
    fun _ i => ⟨(a i).1, (a i).2.1⟩
  obtain ⟨y, hy, ny⟩ := (keep_sample hR (fun j => a (q j)) (hw 0).1 (hw 0).2).2.2
  refine ⟨s ∘ q, r, hs.comp hq, hr, v ∘ q, w 0, (hw 0).1,
    ⟨y, Metric.closedBall_subset_ball (half_lt_self hR) hy, norm_pos_iff.mp (hb.trans_le ny)⟩,
    (hw 0).2, ?_⟩
  intro i l hl z hz
  obtain ⟨m, hm, e⟩ := (hv (q i)).2 l hl z hz
  refine ⟨m, hm, ?_⟩
  filter_upwards [e, hr.tendsto_atTop.eventually_ge_atTop (k (q i))] with N hN large
  simpa only [G, max_eq_right large, Function.comp_apply] using hN

#print axioms PhysicalSector.Sample
#print axioms PhysicalSector.Samples
#print axioms PhysicalSector.keep_sample
#print axioms PhysicalSector.repeated_selection
end PhysicalSector
