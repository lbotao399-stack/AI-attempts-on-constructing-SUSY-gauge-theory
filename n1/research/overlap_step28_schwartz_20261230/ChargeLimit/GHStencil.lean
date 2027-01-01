import ChargeLimit.GHTaylor

/-! A five-point stencil eliminates the whole fourth-order term and has zero total on the periodic grid. -/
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
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
variable {C a₀ : ℝ} {f : ℝ → ℝ}

def stencil (f : ℝ → ℝ) (a : ℝ) :=
  (16 * Screening.even f a - Screening.even f (2*a)) / 12

lemma centered (ha : 0 < a₀) (hf : ContDiff ℝ 5 f)
    (hk : ∀ y, |y| ≤ a₀ → ‖iteratedDeriv 5 f y‖ ≤ C) :
    |Screening.even f a₀ - (Screening.quad f * a₀^2 + iteratedDeriv 4 f 0 * a₀^4/24)| ≤
      C*a₀^5/24 := by
  have hp := abs_le.mp (one_side ha hf (fun y hy => hk y (by rw [abs_of_nonneg hy.1]; exact hy.2)))
  have hn : ContDiff ℝ 5 (fun x => f (-x)) := by fun_prop
  have hm : ∀ y ∈ Icc 0 a₀, ‖iteratedDeriv 5 (fun x => f (-x)) y‖ ≤ C := by
    intro y hy
    have hv := hk (-y) (by rw [abs_neg,abs_of_nonneg hy.1]; exact hy.2)
    simpa [iteratedDeriv_comp_neg] using! hv
  have hh := abs_le.mp (one_side ha hn hm)
  rw [← polynomial_even,Screening.even,abs_le]
  constructor <;> linarith

theorem stencil_bound (ha : 0 < a₀) (hf : ContDiff ℝ 5 f)
    (hk : ∀ y, |y| ≤ 2*a₀ → ‖iteratedDeriv 5 f y‖ ≤ C) :
    |Screening.quad f * a₀^2 - stencil f a₀| ≤ C * a₀^5 / 6 := by
  have hp := abs_le.mp (centered ha hf fun y hy => hk y (by linarith))
  have hn := abs_le.mp (centered (by positivity : 0 < 2*a₀) hf hk)
  rw [abs_le,stencil]
  constructor <;> linarith

end ChargeLimit.VectorLoop.Holonomy
