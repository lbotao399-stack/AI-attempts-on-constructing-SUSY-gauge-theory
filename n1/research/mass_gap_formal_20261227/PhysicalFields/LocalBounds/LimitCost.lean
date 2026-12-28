import LocalBounds.ColumnCost
import LocalBounds.WordStrong

/-!
# Both untruncated columns of an odd word have a uniform constant

Use the original polynomial bound on every approximant before taking
the two norm limits. In particular the chosen norm of the limiting
table does not enter the constant.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
local notation "OpH" => H →L[ℂ] H
variable (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    {W : ℕ → Ops D} {M : ℝ} {n : ℕ} (h : wholeBounds s W M n) (b : ContDiffBump (0:ℝ))

theorem Compose.word_column_cost :
    let U := lineOperator g pos (limitPoint m h) (timeBump b) 0
    ‖s.right zero_le_one U‖ ≤ columnCost n M (timeBump b) ∧
    ‖s.right zero_le_one U.dagger‖ ≤ columnCost n M (timeBump b) := by
  have k := word_right g pos h zero_le_one (timeBump b)
  constructor
  · apply le_of_tendsto ((continuous_fst.tendsto _).comp k).norm
    exact Eventually.of_forall fun j => line_column_cost g pos (wordPoint h j) (timeBump b) 0
  · apply le_of_tendsto ((continuous_snd.tendsto _).comp k).norm
    filter_upwards with j
    change ‖s.right zero_le_one (lineOperator g pos (wordPoint h j) (timeBump b) 0).dagger‖ ≤ _
    rw [bump_adjoint]
    exact line_column_cost g pos (oppositePoint (wordPoint h j)) (timeBump b) 0

def Compose.unitBoxCost (n : ℕ) (M R : ℝ) (b : ContDiffBump (0:ℝ)) (f : 𝓢(Spatial, ℂ)) :=
  2 * oddConstant (R+R) (columnCost n M (timeBump b)) (columnCost n M (timeBump b)) f

theorem Compose.word_box_cost (R : ℝ) (f : 𝓢(Spatial, ℂ)) :
    boxCost s zero_le_one (lineOperator g pos (limitPoint m h) (timeBump b) 0) R f ≤
      unitBoxCost n M R b f := by
  obtain ⟨h₁,h₂⟩ := word_column_cost g pos h b
  unfold boxCost unitBoxCost oddConstant
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ _)
      (pow_le_pow_left₀ (norm_nonneg _) h₂ _)) ?_)) (by norm_num)
  exact mul_nonneg measureReal_nonneg (integral_nonneg fun _ => sq_nonneg _)

#print axioms XuGap.Compose.word_column_cost
#print axioms XuGap.Compose.word_box_cost
end XuGap
