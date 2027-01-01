import ChargeLimit.HaarColumns

/-! An exact Jacobian in ordered link angles with the physical factor of one half. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

open Thermal.Model (inward)
open Adapter (old)
open Matrix

theorem cosine (u : Vec) :
    (linear ((link u)⁻¹).val u).det = Real.cos (u 1) := by
  let L := linear ((link u)⁻¹).val u
  have he (i j : Fin 3) : LinearMap.toMatrix' L.toLinearMap i j = L (basis j) i := rfl
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix',det_fin_three]
  simp only [he,L,col0,col1,col2]
  simp
  linear_combination Real.cos (u 1) * Real.sin_sq_add_cos_sq (u 2)

theorem one_jac (u : Vec) : value (link u) u = |Real.cos (u 1)| := by rw [value,cosine]

end ChargeLimit.LocalHaar
