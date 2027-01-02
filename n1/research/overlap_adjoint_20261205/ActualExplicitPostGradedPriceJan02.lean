import ActualCorrectedProtectedPostAnalyticJan02

/-! Exact positive grade price of the literal original short
post coefficient. Price before summing the three graded
Taylor pieces and separate wave insertion. Actual derivative
hit/compact/kernel envelopes remain genuine analytic inputs. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section

def actualExplicitPostShortGradePriceJan02
    (F:ℝ→ℂ→ℂ)(outer:ℝ)(ω ζ:ℂ):ℝ:=
  if outer=0 then 0 else
    (∑i:Fin 3,‖ζ‖^(i.val+1)*‖actualOldOccupiedPostShortGrade432 (fun s=>F s 0) outer i‖)+
      ‖ζ‖*‖(outer:ℂ)*(F 1 ω-F 1 0)‖

theorem actualExplicitPostShortGradePriceNonnegJan02(F:ℝ→ℂ→ℂ)(outer:ℝ)(ω ζ:ℂ):
    0≤actualExplicitPostShortGradePriceJan02 F outer ω ζ:=by
  unfold actualExplicitPostShortGradePriceJan02
  split
  · norm_num
  · positivity

theorem actualExplicitPostShortGradePriceBoundJan02(F:ℝ→ℂ→ℂ)(outer:ℝ)(ω ζ:ℂ):
    ‖actualCorrectedPostShortGradeJan02 F outer ω ζ‖≤
      actualExplicitPostShortGradePriceJan02 F outer ω ζ:=by
  by_cases h0:outer=0
  · simp [actualCorrectedPostShortGradeJan02,actualExplicitPostShortGradePriceJan02,h0]
  · simp only [actualCorrectedPostShortGradeJan02,actualExplicitPostShortGradePriceJan02,
      if_neg h0,actualOldOccupiedPostGradePolynomial432]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,norm_pow]
    · rw [mul_assoc,norm_mul]
end
end Step17Source.Occupied.Marked
