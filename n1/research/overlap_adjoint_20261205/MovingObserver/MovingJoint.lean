import MovingSupport
import MovingActual

/-! Integrability and the expectation bound for the error itself.
No additional measurability assumption on the spectral total. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open MeasureTheory XuGap.PositiveHistory XuGap.OriginalMeasure
variable (s : ActualU1ResidualStage) {Ω τ : Type*} [MeasurableSpace Ω] [DecidableEq τ]
  (ν : Measure Ω) (links : Ω → s.reference.gaugeConfig)
  (d : ℕ)
  (z : Ω → Fin (2*d) → s.reference.slots → ℂ)
  (F : Ω → Fine s.reference.geometry.n →ₗ[ℂ] Fine s.reference.geometry.n)

theorem integrated_cells
    {m : ℕ} (B : Ω → Fine s.reference.geometry.n →ₗ[ℂ] Fine m)
    (hl : Measurable links)
    (hp : Measure.map links ν = linkMeasure s.reference.geometry.n)
    (hρ : 0 < s.rho) {W R e h : ℝ} (hh : 0 < h) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (E : Set Ω) (hE : MeasurableSet E)
    (he : (sea s.reference ν links s.mass).real E ≤ e)
    (hF : ∀ᵐ ω ∂sea s.reference ν links s.mass,
      Readable (links ω) (B ω) s.mass (rate s h E ω) (F ω))
    (hread : ∀ f : Ω → s.reference.slots → ℂ, Measurable f →
      Measurable (fun ω => row (F ω (column (f ω)))))
    (hz' : ∀ j, Measurable fun ω => z ω j)
    (hz : ∀ ω j, rowSize (z ω j) ≤ R)
    (k : Plan d → Ω → ℝ → Fin (2*d) → Fin (2*d) → Bool × Bool)
    (cell : Plan d → Ω → (Fin d → ℝ) → τ)
    (w : Plan d → Ω → (Fin d → ℝ) → ℂ) (t : Ω → Finset τ)
    (hk : ∀ p i j, MeasurableSet {u : Ω × ℝ | (k p u.1 u.2 i j).1 = true} ∧
      MeasurableSet {u : Ω × ℝ | (k p u.1 u.2 i j).2 = true})
    (hc' : ∀ p q, MeasurableSet {u : Ω × (Fin d → ℝ) × (Fin d → ℝ) |
      cell p u.1 u.2.1 = cell q u.1 u.2.2})
    (hw' : ∀ p, Measurable (fun u : Ω × (Fin d → ℝ) => w p u.1 u.2))
    (hc : ∀ ω, ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      cell p ω f ∈ t ω)
    (hw : ∀ ω, ∀ p ∈ plans d, ∀ f ∈ Fintype.piFinset (fun _ : Fin d => heights (links ω)),
      ‖w p ω f‖ ≤ W) :
    let law := sea s.reference ν links s.mass
    let Y := flagError s links d z (readRows s d z F) k cell w t
    let G := fun ω => price s d W R * rate s h E ω
    Integrable G law ∧ (∀ᵐ ω ∂law, ‖Y ω‖ ≤ G ω) ∧
    (∫ ω, G ω ∂law) ≤ price s d W R * (2/h + e/s.mass) ∧
    Integrable Y law ∧ (∫ ω, Y ω ∂law) ≤ price s d W R * (2/h + e/s.mass) := by
  obtain ⟨hg,hb,hg',hi⟩ :=
    joint_price s ν links d z F B hl hp hρ hh hW hR E hE he hF hz k cell w t hc hw
  exact ⟨hg,hb,hg',hi (supported_flags s links d z (readRows s d z F) k cell w t ν hl
    hz' (fun j => hread _ (hz' j)) hk hc' hw' hc)⟩

#print axioms XuGap.MovingObserver.integrated_cells

end XuGap.MovingObserver
