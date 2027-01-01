import ChargeLimit.LimitResidual

/-! Sufficient growth conditions for a per-link and a whole-fiber one-loop limit with the period varying. -/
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

theorem growing (hc : IsCutoff c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type*} {l : Filter ι} {n : ι → ℕ+}
    {B : ι → ℝ} {U : (i : ι) → GaugeField (n i)},
      Tendsto B l atTop → (∀ᶠ i in l, linkSq chord (U i) < δ) →
      (Tendsto (fun i => (m (n i):ℝ) / B i) l (𝓝 0) →
        Converges c l U B (fun i => (m (n i):ℝ))) ∧
      (Tendsto (fun i => (m (n i):ℝ)^3 / B i) l (𝓝 0) →
        Converges c l U B (fun _ => 1)) := by
  obtain ⟨δ,hd,h⟩ := limits hc
  refine ⟨δ,hd,?_⟩
  intro ι l n B U hb hv
  constructor
  · intro hm
    have ht := width_limit hb hm
    refine h hb hv (Eventually.of_forall fun _ => m_pos _) ht (ht.congr' ?_)
    refine Eventually.of_forall fun i => ?_
    simp only [errorScale,mul_div_cancel_left₀ _ (m_pos _).ne']
  intro hm
  have ht := scale_limit hb hm
  refine h hb hv (Eventually.of_forall fun _ => one_pos) ?_ (by simpa using ht)
  have hh := hb.eventually (eventually_ge_atTop (1:ℝ))
  exact squeeze_zero' (hh.mono fun _ hi => (width_pos _ hi).le) (hh.mono fun _ hi => width_le _ hi) ht

lemma small_width (hb : Tendsto B l atTop)
    (hw : ∀ᶠ i in l, 0 < w i ∧ w i ≤ 1)
    (he : Tendsto (fun i => errorScale (n i) (B i) / w i) l (𝓝 0)) :
    Tendsto (fun i => width (n i) (B i)) l (𝓝 0) := by
  have hh := hb.eventually (eventually_ge_atTop (1:ℝ))
  refine squeeze_zero' (hh.mono fun _ hi => (width_pos _ hi).le) ?_ he
  filter_upwards [hh,hw] with i hi hv
  exact (width_le _ hi).trans ((le_div_iff₀ hv.1).mpr
    (mul_le_of_le_one_right (scale_pos _ hi).le hv.2))

end ChargeLimit.Saddle
