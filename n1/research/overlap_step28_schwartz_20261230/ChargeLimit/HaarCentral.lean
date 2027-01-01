import ChargeLimit.HaarProduct
import ChargeLimit.HaarLogCos
import ChargeLimit.AsymGaussian

/-! Product cosine formula and volume-free quadratic domination of the Jacobian. -/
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

def cosines (u : Space E) := ∏ i, |Real.cos (u i 1)|

theorem factor (u : Space E) : jac (put u) u = cosines u := by
  rw [jac_links (x:=put u) (u:=u) (fun i => chart_diff (u i))]
  exact Finset.prod_congr rfl fun i _ => one_jac (u i)

lemma positive (h : ‖u‖ ≤ 1) : 0 < cosines u := by
  apply Finset.prod_pos
  intro i _
  rw [← one_jac]
  exact (site_bound ((norm_le_pi_norm u i).trans h)).1

theorem log_bound (h : ‖u‖ ≤ 1) :
    -Asymptotic.size u ≤ Real.log (cosines u) ∧ Real.log (cosines u) ≤ 0 := by
  have he (i : E) := site_bound ((norm_le_pi_norm u i).trans h)
  rw [cosines,Real.log_prod (f:=fun i => |Real.cos (u i 1)|)
    (fun i _ => by rw [← one_jac]; exact (he i).1.ne')]
  simp_rw [← one_jac]
  constructor
  · rw [Asymptotic.size,← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ =>
      (neg_le_neg (Finset.single_le_sum (f:=fun j => (u i j)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ (1 : Fin 3)))).trans (he i).2.1
  exact Finset.sum_nonpos fun i _ => (he i).2.2

end ChargeLimit.LocalHaar
