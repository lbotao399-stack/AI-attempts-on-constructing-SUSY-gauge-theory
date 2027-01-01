import ChargeLimit.TurnPositive
import ChargeLimit.LimitExchange
import ChargeLimit.DiskJetVarying

/-! A single domain for both finite-temperature correction bounds, without a separate nonvanishing condition. -/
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

theorem full_estimate (hc : IsCutoff c) :
    ∃ δ r K : ℝ, 0 < δ ∧ 0 < r ∧ 0 < K ∧
    ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ+} (V : GaugeField N), linkSq chord V < δ → width N β ≤ r →
      Regular V ∧ 0 < pf V ∧ 0 < TreeHaar.density β c V ∧
      0 < Asymptotic.Gaussian.determinant (energy V) ∧
      0 < Thermal.Signed.density β c V ∧
      signedDeviation β c V = deviation β c V ∧
      |deviation β c V| ≤ K * errorScale N β ∧
      |signedDeviation β c V| ≤ K * errorScale N β := by
  obtain ⟨δ,r,K,hd,hr,hk,h⟩ := quantitative hc
  obtain ⟨ε,hε,hp⟩ := ComplexLink.positive
  refine ⟨min δ ε,r,K,lt_min hd hε,hr,hk,?_⟩
  filter_upwards [h] with β hβ
  intro N V hv hw
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hv
  obtain ⟨hg,hq⟩ := hp _ hy
  have ht : 0 < pf V := hq _
  obtain ⟨hu,hs,he,hf⟩ := hβ _ hx hw
  obtain ⟨ha,hb,hc'⟩ := hf ht
  exact ⟨hg,ht,hu,hs,ha,hb,he,hc'⟩

def Both (c : SU2 → ℝ) (l : Filter ι) {n : ι → ℕ+}
    (U : (i : ι) → GaugeField (n i)) (B w : ι → ℝ) :=
  (∀ᶠ i in l, Regular (U i) ∧ 0 < pf (U i) ∧ 0 < TreeHaar.density (B i) c (U i) ∧
    0 < Asymptotic.Gaussian.determinant (energy (U i)) ∧
    0 < Thermal.Signed.density (B i) c (U i)) ∧
  Tendsto (fun i => deviation (B i) c (U i) / w i) l (𝓝 0) ∧
  Tendsto (fun i => signedDeviation (B i) c (U i) / w i) l (𝓝 0)

lemma Converges.both (h : Converges c l U B w)
    (hp : ∀ᶠ i in l, Regular (U i) ∧ 0 < pf (U i)) : Both c l U B w := by
  obtain ⟨hg,he,hs⟩ := h
  obtain ⟨hd,ht⟩ := hs (hp.mono fun i hi => hi.2)
  refine ⟨?_,he,ht⟩
  filter_upwards [hg,hp,hd] with i h₁ h₂ h₃
  exact ⟨h₂.1,h₂.2,h₁.1,h₁.2,h₃⟩

end ChargeLimit.Saddle
