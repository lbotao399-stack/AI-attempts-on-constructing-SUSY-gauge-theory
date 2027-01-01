import ChargeLimit.FSAmplitude
import ChargeLimit.FitShift

/-! Exact cancellation of all contributions from the common constrained action in raw nonzero log-density ratios. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}
variable {α : Type} {l : Filter α} {n m : α → ℕ+} {a : ℝ}
variable {b d : α → ℝ} {c g : α → SU2 → ℝ}
open HardStep (matter experiment schurCost)
open Screening (wilsonCost)
variable {w : SU2 → ℝ} {τ σ : α → ℝ} {β : ℝ}
open BoxLaw (Channel Live matterRatio matterShift split_reading live_and_error)

lemma difference (h₀ : Live β w i j N 0) (ht : Live β w i j N t) (hp : 0 < β)
    (hz : t ≠ 0) (n : 4 ≤ N.val) (e : i ≠ j) :
    BoxLaw.Channel.signed.observed w i j N t β - BoxLaw.Channel.gauge.observed w i j N t β =
      experiment β w i j N t * (wilsonCost N / schurCost i j N) := by
  have hs := BoxLaw.Channel.signed.adjust h₀ ht hp hz n e
  have hg := BoxLaw.Channel.gauge.adjust h₀ ht hp hz n e
  rw [← HardStep.difference,sub_mul]
  simp only [BoxLaw.Channel.measured] at hs hg
  rw [← hs,← hg]
  ring

lemma readout (hc : IsCutoff w) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, 0 < b y) (hz : ∀ᶠ y in l, τ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((n y).val:ℝ)^3) l (𝓝 0)) :
    ∀ᶠ y in l, (0 < matterRatio i j (n y) (τ y) ∧
      (∀ p : Channel, 0 < p.ratio (b y) w i j (n y) (τ y)) ∧
      BoxLaw.Channel.signed.observed w i j (n y) (τ y) (b y) -
        BoxLaw.Channel.gauge.observed w i j (n y) (τ y) (b y) = matterShift i j (n y) (τ y) ∧
      matterShift i j (n y) (τ y) =
        experiment (b y) w i j (n y) (τ y) * (wilsonCost (n y) / schurCost i j (n y))) := by
  obtain ⟨δ,K,hd,_,h⟩ := live_and_error hc
  have ht' := HardStep.amplitude hn (ht.eventually (ge_mem_nhds zero_lt_one))
  filter_upwards [hn.eventually (eventually_ge_atTop 4),hb,hz,ht'.eventually (ge_mem_nhds hd)]
    with y h₁ h₂ h₃ h₄
  have hu := (h h₁ h₂ (t:=0) (by simpa using hd.le) i j).1
  have hv := (h h₁ h₂ h₄ i j).1
  obtain ⟨hp,hs⟩ := split_reading hu hv h₂ h₃
  refine ⟨hp,fun p => (p.formula hu hv h₂ h₃).1,by rw [hs]; ring,?_⟩
  rw [← difference hu hv h₂ h₃ h₁ e,hs]
  ring

end ChargeLimit.FiniteScreen
