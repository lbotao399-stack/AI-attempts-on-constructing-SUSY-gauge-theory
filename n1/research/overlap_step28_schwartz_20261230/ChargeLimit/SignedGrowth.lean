import ChargeLimit.SignedWindow

/-! Changing-period convergence and true one-loop curvature after integrating the massless factor. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

open Fluctuation (gaugeLoop signedLoop pf)
open Asymptotic (Window)

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ+} {B w : ι → ℝ}
  {U : (i : ι) → GaugeField (n i)}

open Fluctuation (gaugeForm response)
open Chart.Coordinates (total_small total_smul total_nonneg)
variable {τ : ι → ℝ} {X : (i : ι) → Tree.Links (n i)}

open Fluctuation (rateShift signedRateShift signedForm loopSecant signedSecant)
open Thermal.Vacuum (curvature)

theorem full_growth (hc : IsCutoff c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type*} {l : Filter ι} {n : ι → ℕ+}
    {B : ι → ℝ} {U : (i : ι) → GaugeField (n i)},
      Tendsto B l atTop → (∀ᶠ i in l, linkSq chord (U i) < δ) →
      (Tendsto (fun i => (m (n i):ℝ) / B i) l (𝓝 0) →
        Both c l U B (fun i => (m (n i):ℝ))) ∧
      (Tendsto (fun i => (m (n i):ℝ)^3 / B i) l (𝓝 0) →
        Both c l U B (fun _ => 1)) := by
  obtain ⟨δ,hd,h⟩ := growing hc
  obtain ⟨ε,hε,hp⟩ := ComplexLink.positive
  refine ⟨min δ ε,lt_min hd hε,?_⟩
  intro ι l n B U hb hv
  obtain ⟨h₁,h₂⟩ := h (U:=U) hb (hv.mono fun _ he => (lt_min_iff.mp he).1)
  have hf : ∀ᶠ i in l, Regular (U i) ∧ 0 < pf (U i) := by
    filter_upwards [hv] with i he
    obtain ⟨hr,hg⟩ := hp _ (lt_min_iff.mp he).2
    exact ⟨hr,hg _⟩
  exact ⟨fun hm => (h₁ hm).both hf,fun hm => (h₂ hm).both hf⟩

theorem full_joint (hc : IsCutoff c) (hb : Tendsto B l atTop) (ht : Tendsto τ l (𝓝 0))
    (hn : ∀ᶠ i in l, τ i ≠ 0) (ha : ∀ᶠ i in l, Forest.mass (X i) ≤ R)
    (he : Tendsto (fun i => errorScale (n i) (B i) / (τ i)^2) l (𝓝 0)) :
    Both c l (fun i => Tree.lift (X i) (τ i)) B (fun i => (τ i)^2) ∧
    Tendsto (fun i => rateShift (B i) c (Tree.lift (X i)) (τ i) -
      gaugeForm c (n i) (X i) (X i) / 2) l (𝓝 0) ∧
    Tendsto (fun i => signedRateShift (B i) c (Tree.lift (X i)) (τ i) -
      signedForm c (n i) (X i) (X i) / 2) l (𝓝 0) := by
  obtain ⟨δ,hδ,h⟩ := ComplexLink.positive
  have hp : ∀ᶠ i in l, Regular (Tree.lift (X i) (τ i)) ∧
      0 < pf (Tree.lift (X i) (τ i)) := by
    filter_upwards [rays_local hδ ht ha] with i hi
    obtain ⟨hr,hg⟩ := h _ hi
    exact ⟨hr,hg _⟩
  obtain ⟨hg,hs⟩ := joint hc hb ht hn ha he
  refine ⟨(ray_law hc hb ht hn ha he).both hp,?_,?_⟩
  · apply hg.congr'
    filter_upwards with i
    rw [(Fluctuation.diagonal hc (X i)).1]
  have hv := (hs (hp.mono fun i hi => hi.2)).sub (Massless.varying ht hn ha)
  rw [sub_zero] at hv
  apply hv.congr'
  filter_upwards with i
  rw [(Fluctuation.diagonal hc (X i)).2]
  ring

end ChargeLimit.Saddle
