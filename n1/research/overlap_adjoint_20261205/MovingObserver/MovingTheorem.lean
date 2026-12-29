import MovingLift
import MovingJoint

/-! One event, one full normalized output and one reading per history.
The choices precede every request, including the degree and cell type.
Data and the tilted moments are finite-stage hypotheses. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open MeasureTheory XuGap.PositiveHistory XuGap.OriginalMeasure

variable (s : ActualU1ResidualStage) {Ω : Type*} [MeasurableSpace Ω]
  (ν : Measure Ω) (links : Ω → s.reference.gaugeConfig)
  {k : ℕ} {Λ : Type*} [Fintype Λ]
  (p : Ω → Site k → Site s.reference.geometry.n × Λ → ℝ)
  (T : Ω → Site k → Site s.reference.geometry.n × Λ → Fibre →ₗᵢ[ℂ] Fibre)
  (b : ℝ) (W : Ω → ℝ)

theorem moving_observer
    (hpath : ∀ i a, Measurable fun ω => p ω i a)
    (hT : ∀ i a v, Measurable fun ω => T ω i a v)
    (hW : Measurable W)
    (hl : Measurable links)
    (hμ : Measure.map links ν = linkMeasure s.reference.geometry.n)
    (hρ : 0 < s.rho) (hm' : s.mass < 1)
    (Z : Ω → Site s.reference.geometry.n → ℝ) (hn : ∀ ω t, 0 ≤ Z ω t)
    {h ε M r P : ℝ} (hh : 0 < h) (hb : 0 < b) (he : 0 < ε) (he' : ε ≤ 1/2)
    (hmh : s.mass^2 ≤ h^2) (hsmall : h^2 ≤ 1/2) (hM : 0 < M) (hr : 0 ≤ r)
    (hi : ∀ i, Integrable (fun ω => marked (links ω) s.mass (Z ω) i)
      (sea s.reference ν links s.mass))
    (hp : ∀ i, (∫ ω, marked (links ω) s.mass (Z ω) i ∂sea s.reference ν links s.mass) ≤ P)
    (B : Set Ω)
    (hd : ∀ ω ∉ B, gaugeDensity s.reference.beta (links ω) ≠ 0 →
      Nonempty (Data (p ω) (T ω) (links ω) b (h^2) ε M r (Z ω))) :
    let law := sea s.reference ν links s.mass
    let C := fun ω => measured (p ω) (T ω) b (W ω)
    let E := toMeasurable law (B ∪ {ω | M < totalMark links Z s.mass (h^2) r ω})
    let e := law.real B + 48 * (s.reference.geometry.n:ℝ)^4 * h^2 * r * P / M
    MeasurableSet E ∧ law.real E ≤ e ∧
    Measurable (fun ω => (normalized (C ω)).toContinuousLinearMap) ∧
    ∃ F : Ω → Fine s.reference.geometry.n →ₗ[ℂ] Fine s.reference.geometry.n,
      Measurable (fun ω => (F ω).toContinuousLinearMap) ∧
      Measurable (fun ω => ((normalized (C ω)).comp (F ω)).toContinuousLinearMap) ∧
      (∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
        Readable (links ω) (C ω) s.mass (rate s h E ω) (F ω) ∧
        (∀ x, LinearMap.adjoint (normalized (C ω)) (normalized (C ω) (F ω x)) = F ω x ∧
          ‖normalized (C ω) (F ω x)‖ = ‖F ω x‖) ∧
        (∀ l (D : Fine k →ₗ[ℂ] Fine l) (x : Fine l),
          F ω (LinearMap.adjoint (D.comp (C ω)) x) = LinearMap.adjoint (D.comp (C ω)) x) ∧
        (ω ∉ E →
          (∀ x, low (links ω) (h^2) x = x →
            Real.exp (W ω) / b * ((1-ε) * ‖x‖^2) ≤ ‖C ω x‖^2 ∧
            (1-ε) * ‖x‖^2 ≤ ‖normalized (C ω) x‖^2) ∧
          (∀ v, normalized (C ω) v = 0 →
            (1-ε)*h^2 * ‖v‖^2 ≤ ‖dirac (links ω) v‖^2) ∧
          (∀ q τ, τ ≤ (1-ε)*h^2 → HiddenGap (links ω) (C ω) q τ))) ∧
      ∀ (d : ℕ) (τ : Type*) [DecidableEq τ]
        (z : Ω → Fin (2*d) → s.reference.slots → ℂ)
        (V R : ℝ), 0 ≤ V → 0 ≤ R →
        (∀ j, Measurable fun ω => z ω j) → (∀ ω j, rowSize (z ω j) ≤ R) →
      ∀ (mask : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
        (cell : Plan d → Ω → (Fin d → ℝ) → τ)
        (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ),
        (∀ p i j, MeasurableSet {u : Ω × ℝ | (mask p u.1 u.2 i j).1 = true} ∧
          MeasurableSet {u : Ω × ℝ | (mask p u.1 u.2 i j).2 = true}) →
        (∀ p q, MeasurableSet {u : Ω × (Fin d → ℝ) × (Fin d → ℝ) |
          cell p u.1 u.2.1 = cell q u.1 u.2.2}) →
        (∀ p, Measurable (fun u : Ω × (Fin d → ℝ) => w p u.1 u.2)) →
        (∀ ω, ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
          cell p ω f ∈ t ω) →
        (∀ ω, ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
          ‖w p ω f‖ ≤ V) →
        let Y := flagError s links d z (readRows s d z F) mask cell w t
        Integrable Y law ∧ (∫ ω, Y ω ∂law) ≤ price s d V R * (2/h + e/s.mass) := by
  obtain ⟨hE,hbudget,F,hF,hread,hf⟩ :=
    actual_selection s ν links p T b W hpath hT hW hl hμ hρ hm' Z hn hh hb he he'
      hmh hsmall hM hr hi hp B hd
  let C := fun ω => measured (p ω) (T ω) b (W ω)
  have hc := measurable_paths p T b W hpath hT hW
  refine ⟨hE,hbudget,measurable_output C hc,F,hF,measurable_lift C F hc hF,?_,?_⟩
  · intro ω ha
    obtain ⟨hv,hg⟩ := hf ω ha
    exact ⟨hv,canonical_lift _ hv,fun _ => canonical_retained _ hv,hg⟩
  · intro d τ _ z V R hV hR hz' hz mask cell w t hk hc' hw' ht hw
    have hsel := (stage_admitted s ν links hl).mono (fun ω ha => (hf ω ha).1)
    exact (integrated_cells s ν links d z F C hl hμ hρ hh hV hR _ hE hbudget
      hsel hread hz' hz mask cell w t hk hc' hw' ht hw).2.2.2

#print axioms XuGap.MovingObserver.moving_observer

end XuGap.MovingObserver
