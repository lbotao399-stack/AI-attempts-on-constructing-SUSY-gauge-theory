import ChargeLimit.AliasWave

/-! Closed rational Schur multiplier and its small-momentum error through second order. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.AxialSchur

open Whitney (Sites Scalar Edges Bit root node lo hi hi_ne lo_ne hi_self lo_self
  mass dot diff back lap curl wilson down energy schur)
variable {N : ℕ+} {i j k l d : Fin 4} {x y : Sites N} {b : Bit}
variable {f g : Scalar N} {t s u r : ℝ}

def loss (t : ℝ) := 6*t/(32+t) + 5*t/(96+t)
def ratio (t : ℝ) := (1 + loss t)⁻¹
def scale (t : ℝ) := t * ratio t / 4

lemma loss_pos (ht : 0 < t) : 0 < loss t := by unfold loss; positivity

lemma ratio_pos (ht : 0 < t) : 0 < ratio t := inv_pos.mpr (by linarith [loss_pos ht])

lemma ratio_lt (ht : 0 < t) : ratio t < 1 := inv_lt_one_of_one_lt₀ (by linarith [loss_pos ht])

lemma ratio_identity (ht : 0 < t) : ratio t * (1 + loss t) = 1 :=
  inv_mul_cancel₀ (by linarith [loss_pos ht])

lemma loss_le (ht : 0 < t) : loss t ≤ 23/96 * t := by
  calc
    _ ≤ 6*t/32 + 5*t/96 :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    _ = _ := by ring

lemma normal (ht : 0 < t) (z : ℝ) :
    scale t * (2*z/t + 6*z/(t+32) + 6*z/(t+32) + 10*z/(t+96)) = z/2 := by
  have h : t * (2*z/t + 6*z/(t+32) + 6*z/(t+32) + 10*z/(t+96)) =
      2*z*(1+loss t) := by
    rw [loss,add_comm 32 t,add_comm 96 t]
    field_simp
    ring
  rw [scale]
  linear_combination ratio t / 4 * h + z / 2 * ratio_identity ht

end ChargeLimit.AxialSchur
