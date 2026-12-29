import MovingProbability

/-! Application to the actual U1 residual stage under the original Haar
pushforward. The only exceptional inputs are the geometric box event
and a moment per microscopic coordinate on this very law. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open MeasureTheory XuGap.PositiveHistory XuGap.OriginalMeasure

variable (s : ActualU1ResidualStage) {Ω : Type*} [MeasurableSpace Ω]
  (ν : Measure Ω) (links : Ω → s.reference.gaugeConfig)
  {m : ℕ} {Λ : Type*} [Fintype Λ]
  (p : Ω → Site m → Site s.reference.geometry.n × Λ → ℝ)
  (T : Ω → Site m → Site s.reference.geometry.n × Λ → Fibre →ₗᵢ[ℂ] Fibre)
  (b : ℝ) (W : Ω → ℝ) (q τ : ℝ)

def failure := {ω | ¬ HiddenGap (links ω) (measured (p ω) (T ω) b (W ω)) q τ}

theorem failure_measurable
    (hD : Measurable fun ω => (dirac (links ω)).toContinuousLinearMap)
    (hB : Measurable fun ω => (measured (p ω) (T ω) b (W ω)).toContinuousLinearMap) :
    MeasurableSet (failure s links p T b W q τ) :=
  measurable_failure q τ links _ hD hB

theorem stage_transfer
    (hl : Measurable links)
    (hμ : Measure.map links ν = linkMeasure s.reference.geometry.n)
    (hρ : 0 < s.rho)
    (Z : Ω → Site s.reference.geometry.n → ℝ) (hn : ∀ ω t, 0 ≤ Z ω t)
    {μ ε M r P : ℝ} (hb : 0 < b) (he : 0 < ε)
    (hmμ : s.mass^2 ≤ μ) (hsmall : μ ≤ 1/2) (hM : 0 < M) (hr : 0 ≤ r)
    (hτ : τ ≤ (1-ε)*μ)
    (hi : ∀ i, Integrable (fun ω => marked (links ω) s.mass (Z ω) i)
      (sea s.reference ν links s.mass))
    (hp : ∀ i, (∫ ω, marked (links ω) s.mass (Z ω) i ∂sea s.reference ν links s.mass) ≤ P)
    (B : Set Ω)
    (hd : ∀ ω ∉ B, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      Nonempty (Data (p ω) (T ω) (links ω) b μ ε M r (Z ω))) :
    let law := sea s.reference ν links s.mass
    let cost := law.real B + 48 * (s.reference.geometry.n:ℝ)^4 * μ * r * P / M
    let F := failure s links p T b W q τ
    law.real F ≤ cost ∧
    ∀ (Y : Ω → ℝ) (K : ℝ), 0 ≤ K → IntegrableOn Y F law →
      (∀ᵐ ω ∂law, Y ω ≤ K) → (∫ ω in F, Y ω ∂law) ≤ cost * K := by
  haveI := stage_probability s ν links hl hμ hρ
  have hm := residual_mass_pos s hρ
  let F := failure s links p T b W q τ
  let law := sea s.reference ν links s.mass
  have h : ∀ᵐ ω ∂law, ω ∉ B → totalMark links Z s.mass μ r ω ≤ M → ω ∉ F := by
    filter_upwards [stage_admitted s ν links hl] with ω ha
    intro hw ht hf
    obtain ⟨d⟩ := hd ω hw ha
    have hh := physical_estimate (p ω) (T ω) (links ω) b μ ε M r (Z ω) d
      (W ω) s.reference.beta s.mass ha hm hmμ hsmall hr (hn ω) hb he ht
    exact hf (hh.2.2 q τ hτ)
  have hu := failure_budget law links Z s.mass μ r M B
    ((sq_nonneg _).trans hmμ) hr hM hn hi hp F h
  exact ⟨hu,fun Y _ hK hI hY => weighted_failure law F hu Y hI hK hY⟩

#print axioms XuGap.MovingObserver.failure_measurable
#print axioms XuGap.MovingObserver.stage_transfer

end XuGap.MovingObserver
