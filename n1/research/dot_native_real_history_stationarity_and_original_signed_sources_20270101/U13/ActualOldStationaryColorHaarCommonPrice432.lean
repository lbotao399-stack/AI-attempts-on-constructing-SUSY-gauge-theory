import ActualOldStationaryMeasuredDegreePhysicalPrice432

/-! True normalized Paper SU2 Haar tensor projection of the
actual measured stationary graph. Complete finite color
coefficient sum is a common positive cap; no new physical
gauge draw and no loss in volume. Source-only. -/
namespace Step17Source.Occupied.Marked
open MeasureTheory Matrix
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{k:ℕ}
variable (B:ActualStationaryGraphTensor N k)
variable (i j:SpinSite N)(route:List Step)(es:Fin k→ActualStationaryLink N)

def actualOldStationaryMeasuredAllColorPrice432:ℝ:=
  ∑ds:Fin k→Fin 3,∑s:Fin 3,∑t:Fin 3,‖B i j route es ds s t‖

theorem actualOldStationaryColorConjugationPrice432(u:Paper.SU2)(ds:Fin k→Fin 3)(a b:Fin 3):
    ‖(Paper.adjoint u*B i j route es ds*star (Paper.adjoint u)) a b‖≤
      ∑s:Fin 3,∑t:Fin 3,‖B i j route es ds s t‖:=by
  simp only [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑t:Fin 3,∑s:Fin 3,‖B i j route es ds s t‖:=by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul,Matrix.star_apply,norm_star]
      apply (mul_le_of_le_one_right (norm_nonneg _)
        (actualOldHistoryPaperAdjointEntryNorm432 u b t)).trans
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro s _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (actualOldHistoryPaperAdjointEntryNorm432 u a s)
    _=_:=Finset.sum_comm

theorem actualOldStationaryColorAverageCommonBound432(cs:Fin k→Fin 3)(a b:Fin 3):
    ‖actualStationaryGraphColorAverage B i j route es cs a b‖≤
      actualOldStationaryMeasuredAllColorPrice432 B i j route es:=by
  unfold actualStationaryGraphColorAverage actualOldStationaryMeasuredAllColorPrice432
  have hu:∀u:Paper.SU2,‖∑ds:Fin k→Fin 3,
      (∏q,Paper.adjoint (u⁻¹) (ds q) (cs q))*
      (Paper.adjoint u*B i j route es ds*star (Paper.adjoint u)) a b‖≤
      ∑ds:Fin k→Fin 3,∑s:Fin 3,∑t:Fin 3,‖B i j route es ds s t‖:=by
    intro u
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro ds _
    rw [norm_mul]
    have hp:‖∏q,Paper.adjoint (u⁻¹) (ds q) (cs q)‖≤1:=by
      rw [norm_prod]
      simpa using Finset.prod_le_prod (fun q _=>norm_nonneg _)
        (fun q _=>actualOldHistoryPaperAdjointEntryNorm432 u⁻¹ (ds q) (cs q))
    exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans
      (actualOldStationaryColorConjugationPrice432 B i j route es u ds a b)
  simpa using (MeasureTheory.norm_integral_le_of_norm_le_const
    (μ:=Paper.haar) (Filter.Eventually.of_forall hu))

end
end Step17Source.Occupied.Marked
