import ChargeLimit.BoxTail
import ChargeLimit.BoxGlobal

/-! Quantitative Laplace bound with a true whole-group tail and a common positive central factor. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Asymptotic (Window)
variable {C : Constants} {G : Geometry} {D : Window E}

variable (H : Fits G ρ D) (Y : Model C A q)

def Doubling (A q : Links E → ℝ) (t K : ℝ) :=
  0 < total A q t ∧ total A q (t/2) ≤ Real.exp (K*(Fintype.card E:ℝ)) * total A q t

include H Y in
theorem comparison (hk : 0 < K) (ht : 0 < t) (hd : Doubling A q t K)
    (hr : 0 < ρ) (hs : ρ ≤ C.r) (hc : drift G C*ρ ≤ 1/2) (hl : tail G C K E t ρ ≤ 1/2) :
    |Real.log (total A q t) - Real.log (centerMass D A q)| ≤
      expense G C * (Fintype.card E:ℝ) * ρ + 2 * tail G C K E t ρ := by
  have hx := center_pos D Y
  refine two_sides hd.1 hx (Real.exp_pos _).le hl ?_ ?_
  · apply (global_hi H Y ht).trans
    refine add_le_add (integral_hi H Y hr hs hc ht) ?_
    refine (mul_le_mul_of_nonneg_left hd.2 (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (haar_tail G C K E t ρ) hd.1.le
  refine (integral_lo H Y hr hs ht).trans (add_le_add (local_below D Y ht) ?_)
  rw [mul_assoc (centerMass D A q)]
  exact mul_le_mul_of_nonneg_left (gaussian_tail G C hk E t (hs.trans C.small)) hx.le

end ChargeLimit.Saddle
