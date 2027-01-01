import ChargeLimit.GMCoupled

/-! The logarithmic differences of the finite reference along arbitrary positive limiting period ratios. -/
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

theorem gauge_step (e : i ≠ j) (hm : 0 < m) (ha : 0 < a)
    (hn : Tendsto (fun y => (n y).val) l' atTop)
    (hp : Tendsto (fun y => (p' y).val) l' atTop)
    (h : Tendsto (fun y => ((p' y).val:ℝ) / (n y).val) l' (𝓝 a)) :
    Tendsto (fun y => gauge (p' y) i j m - gauge (n y) i j m)
      l' (𝓝 (beta * Real.log a)) :=
  FiniteScreen.compare ha h (gauge_limit e hm hp) (gauge_limit e hm hn)

theorem coupled_step (e : i ≠ j) (hm : 0 < m) (ha : 0 < a)
    (hn : Tendsto (fun y => (n y).val) l' atTop)
    (hp : Tendsto (fun y => (p' y).val) l' atTop)
    (h : Tendsto (fun y => ((p' y).val:ℝ) / (n y).val) l' (𝓝 a))
    (p : ∀ y, Lattice (p' y)) (q : ∀ y, Lattice (n y)) :
    Tendsto (fun y => coupled m (p y) i j - coupled m (q y) i j)
      l' (𝓝 ((-3 / Real.pi^2) * Real.log a)) :=
  FiniteScreen.compare ha h (coupled_limit e hm hp p) (coupled_limit e hm hn q)

theorem measured_step (e : i ≠ j) (hm : 0 < m) (ha : 0 < a)
    (hn : Tendsto (fun y => (n y).val) l' atTop)
    (hp : Tendsto (fun y => (p' y).val) l' atTop)
    (h : Tendsto (fun y => ((p' y).val:ℝ) / (n y).val) l' (𝓝 a))
    (hz : ∀ᶠ y in l', τ y ≠ 0) (hw : ∀ᶠ y in l', σ y ≠ 0)
    (ht : Tendsto (fun y => |τ y| * ((n y).val:ℝ)^3) l' (𝓝 0))
    (hs : Tendsto (fun y => |σ y| * ((p' y).val:ℝ)^3) l' (𝓝 0)) :
    Tendsto (fun y => measured (p' y) i j m (σ y) - measured (n y) i j m (τ y))
      l' (𝓝 ((-3 / Real.pi^2) * Real.log a)) :=
  FiniteScreen.compare ha h (measured_limit e hm hp hw hs) (measured_limit e hm hn hz ht)

end ChargeLimit.VectorLoop.MeshLimit
