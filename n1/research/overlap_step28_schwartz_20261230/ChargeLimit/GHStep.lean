import ChargeLimit.GHMain

/-! Step scaling of the actual periodic first harmonic with or without the massless antiperiodic response. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open MeshLimit (sample strip strip_compact strip_safe)
variable {x y : Space} {C δ m R : ℝ} {p : Base}
open FiniteScreen (period_pos real_top mesh_limit eventually_four)
open FiniteDet (corner)
open Screening (quad Sites)
open RealWave (energy uniform waves)
variable {α : Type} {L : Filter α} {P S : α → ℕ+} {a₀ : ℝ} {τ σ : α → ℝ}

theorem gauge_step (e : i ≠ j) (hm : 0 < m) (ha : 0 < a₀)
    (hn : Tendsto (fun y => (P y).val) L atTop)
    (hp : Tendsto (fun y => (S y).val) L atTop)
    (h : Tendsto (fun y => ((S y).val:ℝ) / (P y).val) L (𝓝 a₀)) :
    Tendsto (fun y => gauge (S y) i j m - gauge (P y) i j m)
      L (𝓝 (beta * Real.log a₀)) :=
  FiniteScreen.compare ha h (gauge_limit e hm hp) (gauge_limit e hm hn)

theorem combined_step (e : i ≠ j) (hm : 0 < m) (ha : 0 < a₀)
    (hn : Tendsto (fun y => (P y).val) L atTop)
    (hp : Tendsto (fun y => (S y).val) L atTop)
    (h : Tendsto (fun y => ((S y).val:ℝ) / (P y).val) L (𝓝 a₀)) :
    Tendsto (fun y => combined (S y) i j m - combined (P y) i j m)
      L (𝓝 ((-3 / Real.pi^2) * Real.log a₀)) :=
  FiniteScreen.compare ha h (combined_limit e hm hp) (combined_limit e hm hn)

theorem measured_step (e : i ≠ j) (hm : 0 < m) (ha : 0 < a₀)
    (hn : Tendsto (fun y => (P y).val) L atTop)
    (hp : Tendsto (fun y => (S y).val) L atTop)
    (h : Tendsto (fun y => ((S y).val:ℝ) / (P y).val) L (𝓝 a₀))
    (hz : ∀ᶠ y in L, τ y ≠ 0) (hw : ∀ᶠ y in L, σ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((P y).val:ℝ)^3) L (𝓝 0))
    (hs : Tendsto (fun y => |σ y| * ((S y).val:ℝ)^3) L (𝓝 0)) :
    Tendsto (fun y => measured (S y) i j m (σ y) - measured (P y) i j m (τ y))
      L (𝓝 ((-3 / Real.pi^2) * Real.log a₀)) :=
  FiniteScreen.compare ha h (measured_limit e hm hp hw hs) (measured_limit e hm hn hz ht)

end ChargeLimit.VectorLoop.Holonomy
