import ChargeLimit.GHWilson

/-! The real first-harmonic gauge and AP Majorana responses with no zero-momentum subtraction. -/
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

def combined (N : ℕ+) (i j : Fin 4) (m : ℝ) :=
  (waves N i j (mesh N*m) - Screening.vacuum (opposite N) i j) / Screening.wilsonCost N

def measured (N : ℕ+) (i j : Fin 4) (m t : ℝ) :=
  waves N i j (mesh N*m) / HardStep.schurCost i j N + BoxLaw.matterShift i j N t

theorem combined_limit (e : i ≠ j) (hm : 0 < m)
    (hn : Tendsto (fun y => (P y).val) L atTop) :
    Tendsto (fun y => combined (P y) i j m - (-3 / Real.pi^2) * Real.log (P y).val)
      L (𝓝 (constant i j m + FiniteScreen.finitePart i j)) := by
  refine ((gauge_limit e hm hn).add (FiniteScreen.constant e hn fun y =>
    opposite (P y))).congr fun y => ?_
  rw [combined,gauge,Screening.screening,← FiniteScreen.beta_add]
  ring

theorem measured_limit (e : i ≠ j) (hm : 0 < m)
    (hn : Tendsto (fun y => (P y).val) L atTop) (hz : ∀ᶠ y in L, τ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((P y).val:ℝ)^3) L (𝓝 0)) :
    Tendsto (fun y => measured (P y) i j m (τ y) - (-3 / Real.pi^2) * Real.log (P y).val)
      L (𝓝 (constant i j m + FiniteScreen.finitePart i j)) := by
  have hh := FiniteScreen.exact_cost e hn (gauge_limit e hm hn)
  refine (hh.add (FiniteScreen.translation e hn hz ht)).congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 4)] with y hy
  rw [gauge,← mul_div_assoc,div_mul_cancel₀ _ (Screening.cost_pos (N:=P y) (by omega)).ne',
    measured,← FiniteScreen.beta_add]
  ring

theorem unit_mass (e : i ≠ j) :
    Tendsto (fun N : ℕ+ =>
      (waves N i j (N.val:ℝ)⁻¹ - Screening.vacuum (opposite N) i j) / Screening.wilsonCost N -
      (-3 / Real.pi^2) * Real.log N.val) atTop
      (𝓝 (constant i j (2*Real.pi)⁻¹ + FiniteScreen.finitePart i j)) := by
  refine (combined_limit e (m:=(2*Real.pi)⁻¹) (by positivity) FiniteScreen.nat_top).congr fun N => ?_
  rw [combined,mesh,show 2*Real.pi / N.val * (2*Real.pi)⁻¹ = (N.val:ℝ)⁻¹ by
    have hn := period_pos N
    field_simp]

end ChargeLimit.VectorLoop.Holonomy
