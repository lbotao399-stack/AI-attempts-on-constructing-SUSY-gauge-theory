import ChargeLimit.BoxAlgebra
import ChargeLimit.BoxOuter

/-! A common exponential remainder for both the Haar and the Gaussian tails. -/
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

def damping (G : Geometry) (C : Constants) := min (penalty G C) (loss G C)
def volumeCost (G : Geometry) (C : Constants) (K : ℝ) := 3 + K + expense G C
def tail (G : Geometry) (C : Constants) (K : ℝ) (E : Type) [Fintype E] (t ρ : ℝ) :=
  Real.exp (volumeCost G C K * (Fintype.card E:ℝ) - damping G C*t^2*ρ^2)

lemma damping_pos (G : Geometry) (C : Constants) : 0 < damping G C :=
  lt_min (penalty_pos _ _) (loss_pos _ _)

lemma volume_pos (G : Geometry) (C : Constants) (hK : 0 < K) : 0 < volumeCost G C K :=
  add_pos (add_pos (by norm_num) hK) (expense_pos _ _)

lemma haar_tail (G : Geometry) (C : Constants) (K : ℝ) (E : Type) [Fintype E] (t ρ : ℝ) :
    Real.exp (3*(Fintype.card E:ℝ) - penalty G C*t^2*ρ^2) *
      Real.exp (K*(Fintype.card E:ℝ)) ≤ tail G C K E t ρ := by
  rw [tail,← Real.exp_add,Real.exp_le_exp,volumeCost]
  have hh : damping G C ≤ penalty G C := min_le_left _ _
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg t)) (sq_nonneg ρ),
    mul_nonneg (expense_pos G C).le (Nat.cast_nonneg (α:=ℝ) (Fintype.card E))]

lemma gaussian_tail (G : Geometry) (C : Constants) (hk : 0 < K) (E : Type) [Fintype E]
    (t : ℝ) (hs : ρ ≤ 1) :
    Real.exp (3*(Fintype.card E:ℝ) - loss G C*t^2*ρ^2) ≤
      Real.exp (-(expense G C*(Fintype.card E:ℝ)*ρ)) * tail G C K E t ρ := by
  rw [tail,← Real.exp_add,Real.exp_le_exp,volumeCost]
  have hh : damping G C ≤ loss G C := min_le_right _ _
  have hm : (0:ℝ) ≤ Fintype.card E := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg t)) (sq_nonneg ρ),mul_nonneg hk.le hm,
    mul_le_of_le_one_right (mul_nonneg (expense_pos G C).le hm) hs]

end ChargeLimit.Saddle
