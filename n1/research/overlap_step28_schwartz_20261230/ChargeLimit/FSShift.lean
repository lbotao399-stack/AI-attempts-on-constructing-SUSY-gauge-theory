import ChargeLimit.FSReadout
import ChargeLimit.FSSchur

/-! The finite part and fixed-ratio change of the exact Pfaffian target translation at nonzero amplitude. -/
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

theorem translation (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop) (hz : ∀ᶠ y in l, τ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((n y).val:ℝ)^3) l (𝓝 0)) :
    Tendsto (fun y => matterShift i j (n y) (τ y) - 2/(3*Real.pi^2)*Real.log (n y).val)
      l (𝓝 (finitePart i j)) := by
  obtain ⟨w,hc,_⟩ := BoxLaw.calibration
  have hb : ∀ᶠ _ : α in l, (0:ℝ) < 1 := Eventually.of_forall fun _ => zero_lt_one
  have hs := readout (b:=fun _ => 1) hc e hn hb hz ht
  refine (exact_cost e hn (amplitude (b:=fun _ => 1) hc e hn hb ht)).congr' ?_
  filter_upwards [hs] with y hy using congrArg (· - _) hy.2.2.2.symm

theorem density_gap (hc : IsCutoff w) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hb : ∀ᶠ y in l, 0 < b y) (hz : ∀ᶠ y in l, τ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((n y).val:ℝ)^3) l (𝓝 0)) :
    (∀ᶠ y in l, ∀ p : Channel, 0 < p.ratio (b y) w i j (n y) (τ y)) ∧
    Tendsto (fun y => BoxLaw.Channel.signed.observed w i j (n y) (τ y) (b y) -
      BoxLaw.Channel.gauge.observed w i j (n y) (τ y) (b y) - 2/(3*Real.pi^2)*Real.log (n y).val)
      l (𝓝 (finitePart i j)) := by
  have hs := readout hc e hn hb hz ht
  refine ⟨hs.mono fun _ hy => hy.2.1,(translation e hn hz ht).congr' ?_⟩
  filter_upwards [hs] with y hy using congrArg (· - _) hy.2.2.1.symm

theorem translation_step (e : i ≠ j) (ha : 0 < a)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hm : Tendsto (fun y => (m y).val) l atTop)
    (h : Tendsto (fun y => ((m y).val:ℝ) / (n y).val) l (𝓝 a))
    (hz : ∀ᶠ y in l, τ y ≠ 0) (hw : ∀ᶠ y in l, σ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((n y).val:ℝ)^3) l (𝓝 0))
    (hs : Tendsto (fun y => |σ y| * ((m y).val:ℝ)^3) l (𝓝 0)) :
    Tendsto (fun y => matterShift i j (m y) (σ y) - matterShift i j (n y) (τ y))
      l (𝓝 (2/(3 * Real.pi^2) * Real.log a)) :=
  compare ha h (translation e hm hw hs) (translation e hn hz ht)

end ChargeLimit.FiniteScreen
