import PairObserver.Support
import PairObserver.Weighted
import MovingActual

/-! The actual moving observer serves all catalogs on its original event. Only the paired weights pay for rejecting a costly minor. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
open XuGap XuGap.MovingObserver
set_option maxHeartbeats 1600000

open MeasureTheory XuGap.PositiveHistory XuGap.OriginalMeasure

variable (s : ActualU1ResidualStage) {Ω : Type*} [MeasurableSpace Ω]
  (ν : Measure Ω) (links : Ω → s.reference.gaugeConfig)
  {k : ℕ} {Λ : Type*} [Fintype Λ]
  (p : Ω → Site k → Site s.reference.geometry.n × Λ → ℝ)
  (T : Ω → Site k → Site s.reference.geometry.n × Λ → Fibre →ₗᵢ[ℂ] Fibre)
  (b : ℝ) (W : Ω → ℝ)


theorem stage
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
    MeasurableSet E ∧ law.real E ≤ law.real B +
      48 * (s.reference.geometry.n:ℝ)^4 * h^2 * r * P / M ∧
    (∃ F : Ω → Fine s.reference.geometry.n →ₗ[ℂ] Fine s.reference.geometry.n,
      Measurable (fun ω => (F ω).toContinuousLinearMap) ∧
      (∀ f : Ω → s.reference.slots → ℂ, Measurable f →
        Measurable (fun ω => row (F ω (column (f ω))))) ∧
      ∀ ω, gaugeDensity s.reference.beta (links ω) ≠ 0 →
        Readable (links ω) (C ω) s.mass (rate s h E ω) (F ω) ∧
        (ω ∉ E → ∀ {L : Type} [DecidableEq L] {d : Finset L → ℝ} {R : ℝ},
          ∀ G : Catalog (centered (links ω) s.mass) d s.mass R,
          ∀ I, 0 < d I → Support (links ω) s.mass h ε (C ω) (F ω) G I)) ∧
    ∀ {L : Type} [DecidableEq L] [Fintype L] (d a : Ω → Finset L → ℝ)
      (R H t : ℝ) (j : Bool), 0 ≤ t →
      (∀ I, Measurable fun ω => d ω I) → (∀ I, Measurable fun ω => a ω I) →
      (∀ᵐ ω ∂law, ∃ G : Catalog (centered (links ω) s.mass) (d ω) s.mass R, G.price = a ω) →
      (∀ᵐ ω ∂law, total (d ω) j ≤ H) →
      (∀ i, Integrable (fun ω => total (d ω) i) law) →
      Integrable (rejected d a j E t) law ∧
      s.mass * t^2 * (∫ ω, rejected d a j E t ω ∂law) ≤
        law.real E * (s.mass*t^2*H) + 2*s.mass * (∫ ω, total (d ω) j ∂law) +
        4*R^2*Fintype.card L * (∫ ω, total (d ω) (!j) ∂law) := by
  classical
  haveI := stage_probability s ν links hl hμ hρ
  obtain ⟨hE,hbudget,F,hF,hread,hf⟩ :=
    actual_selection s ν links p T b W hpath hT hW hl hμ hρ hm' Z hn hh hb he he'
      hmh hsmall hM hr hi hp B hd
  refine ⟨hE,hbudget,⟨F,hF,hread,?_⟩,?_⟩
  · intro ω hw
    obtain ⟨j,z⟩ := hf ω hw
    refine ⟨j,?_⟩
    intro hx L _ d R G I hi
    obtain ⟨h₁,h₂,_⟩ := z hx
    rw [rate,if_neg hx] at j
    exact G.support hw he.le hh (fun x h => (h₁ x h).2) h₂ j I hi
  intro L _ _ d a R H t j ht hd ha hg hu hv
  exact weighted (K:=fun ω => centered (links ω) s.mass) (m:=s.mass) (R:=R)
    (p:=d) (a:=a) (H:=H) (t:=t) j hd ha hE ht hg hu hv

#print axioms PairObserver.stage

end PairObserver
end
