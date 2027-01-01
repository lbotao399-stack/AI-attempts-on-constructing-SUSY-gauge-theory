import ChargeLimit.GMCost
import ChargeLimit.FSCombined

/-! A common period and a common cost for the finite periodic vector and ghost determinant and the massless AP Pfaffian. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}
open Infrared (fractionOf)
variable {α : Type} {l' : Filter α} {n p' : α → ℕ+} {a : ℝ} {τ σ : α → ℝ}

def coupled (m : ℝ) (cut : Lattice N) (i j : Fin 4) :=
  gauge N i j m + Screening.screening cut i j

def measured (N : ℕ+) (i j : Fin 4) (m t : ℝ) :=
  schur N i j m + BoxLaw.matterShift i j N t

theorem coupled_limit (e : i ≠ j) (hm : 0 < m)
    (hn : Tendsto (fun y => (n y).val) l' atTop) (cut : ∀ y, Lattice (n y)) :
    Tendsto (fun y => coupled m (cut y) i j - (-3 / Real.pi^2) * Real.log (n y).val)
      l' (𝓝 (constant i j m + FiniteScreen.finitePart i j)) := by
  refine ((gauge_limit e hm hn).add (FiniteScreen.constant e hn cut)).congr fun y => ?_
  rw [coupled,← FiniteScreen.beta_add]
  ring

theorem measured_limit (e : i ≠ j) (hm : 0 < m)
    (hn : Tendsto (fun y => (n y).val) l' atTop) (hz : ∀ᶠ y in l', τ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((n y).val:ℝ)^3) l' (𝓝 0)) :
    Tendsto (fun y => measured (n y) i j m (τ y) - (-3 / Real.pi^2) * Real.log (n y).val)
      l' (𝓝 (constant i j m + FiniteScreen.finitePart i j)) := by
  refine ((schur_limit e hm hn).add (FiniteScreen.translation e hn hz ht)).congr fun y => ?_
  rw [measured,← FiniteScreen.beta_add]
  ring

theorem unit_scale (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l' atTop) (cut : ∀ y, Lattice (n y)) :
    Tendsto (fun y => coupled (2*Real.pi)⁻¹ (cut y) i j - FiniteScreen.total (cut y) i j)
      l' (𝓝 (correction i j (2*Real.pi)⁻¹)) := by
  have ht := (coupled_limit e (m:=(2*Real.pi)⁻¹) (by positivity) hn cut).sub
    (FiniteScreen.combined e hn cut)
  rw [constant,mul_inv_cancel₀ (by positivity),Real.log_one,mul_zero,sub_zero,
    add_sub_add_right_eq_sub,add_sub_cancel_left] at ht
  exact ht.congr (fun y => sub_sub_sub_cancel_right _ _ _)

end ChargeLimit.VectorLoop.MeshLimit
