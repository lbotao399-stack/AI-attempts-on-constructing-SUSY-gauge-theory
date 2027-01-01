import ChargeLimit.AsymWindow

/-! A plateau at the minimizing group point permits an exponentially small estimate on everything omitted. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

namespace Window
variable (D : Window E) (P : Phase A)

abbrev U := closedBall (0:Space E) D.a

def cut (x : Links E) := max 0 (min 1 (2 - 2*dist x 1 / D.d))

lemma cut_cont : Continuous D.cut :=
  continuous_const.max (continuous_const.min (continuous_const.sub
    ((continuous_const.mul (continuous_id.dist continuous_const)).div_const D.d)))

lemma cut_nonneg (x : Links E) : 0 ≤ D.cut x := le_max_left _ _

lemma cut_le (x : Links E) : D.cut x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma plateau (hx : dist x 1 ≤ D.d/2) : D.cut x = 1 := by
  have he : 2*dist x 1/D.d ≤ 1 := (div_le_iff₀ D.small).mpr (by linarith)
  rw [cut,min_eq_left (by linarith : (1:ℝ) ≤ 2 - 2*dist x 1/D.d),max_eq_right zero_le_one]

lemma cut_one : D.cut 1 = 1 := D.plateau (by rw [dist_self]; exact (half_pos D.small).le)

lemma where_cut (hx : D.cut x ≠ 0) : dist x 1 ≤ D.d := by
  by_contra! h
  have he : 2 ≤ 2*dist x 1/D.d := (le_div_iff₀ D.small).mpr (by linarith)
  exact hx (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr he)))

def far := (D.d/2)^2 / P.K

lemma far_pos : 0 < D.far P := div_pos (pow_pos (half_pos D.small) _) P.pos

lemma beyond (hx : D.cut x ≠ 1) : D.far P ≤ increment A x := by
  have h : D.d/2 ≤ dist x 1 := le_of_not_ge (mt D.plateau hx)
  exact (div_le_iff₀' P.pos).mpr ((pow_le_pow_left₀ (half_pos D.small).le h 2).trans
    ((metric_bound x).trans (P.gap x)))

end Window

end ChargeLimit.Asymptotic
