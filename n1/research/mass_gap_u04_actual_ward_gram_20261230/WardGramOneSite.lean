import XuGap.WardGramColumn

/-!
# A bound per slot implies the full moment with its physical volume
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n : ℕ} [NeZero n] (β m t : ℝ)

theorem sum_column (U : Config n) :
    ∑ j, pointResponse β m t j U =
      density β m 4 t U * energy (resolvent (kernel U m) t ^ 2) := by
  simp only [pointResponse,energy_eq,← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem column_moment (ht : 0 < t) :
    moment β m 4 t n ≤ 8 * ∑ j, ∫ U : Config n, pointResponse β m t j U ∂linkMeasure n := by
  have hi := column_integrable (n := n) β m t ht
  rw [← integral_finset_sum _ (fun j _ => hi j),← integral_const_mul]
  apply integral_mono (measured_integrable _ _ _ _ ht)
    ((integrable_finset_sum _ (fun j _ => hi j)).const_mul _)
  intro U
  simp only [measuredCount,sum_column]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (trace_sandwich _ _ ht).2 (density_nn _ _ _ _ _)

theorem per_slot (ht : 0 < t) (a y C : ℝ)
    (hc : ∀ j, (∫ U : Config n, pointResponse β m t j U ∂linkMeasure n) ≤
        C * a^4 * y * comparison β m 4 t n) :
    moment β m 4 t n ≤ 96 * C * ((n:ℝ)*a)^4 * y * comparison β m 4 t n := by
  apply (column_moment β m t ht).trans
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hc j))
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,slotCount_eq,nsmul_eq_mul]
  push_cast
  ring

#print axioms XuGap.WardGram.sum_column
#print axioms XuGap.WardGram.column_moment
#print axioms XuGap.WardGram.per_slot

end XuGap.WardGram
