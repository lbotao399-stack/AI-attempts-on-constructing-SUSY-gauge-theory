import ThermalWords.LastRow

/-! Append at a missing slot, avoiding the use of an inverse or a nonzero Pfaffian. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable [NeZero N] (M : Kernel N)

theorem extend_contact (s : Skew M) (w : Fin k → Fin N) (b : Fin N) (hb : ∀ j, w j ≠ b) :
    (∑ j, M b j * value M (Fin.addCases w ![b,j])) = value M w := by
  simp_rw [extend_value]
  rw [← last_row,ordered_contact_all _ _ s]
  simp [basisRow,hb,value]

theorem top_repeat {w : Fin N → Fin N} (hw : ¬ Injective w) : value M w = 0 := by
  unfold value
  rw [ordered_balance M _ (r := 0) (by omega)]
  rw [div_eq_mul_inv]
  apply mul_eq_zero_of_left
  refine Finset.sum_eq_zero fun π _ => ?_
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ π i := by
    by_contra! h
    exact hw ((funext h : w = π).symm ▸ π.injective)
  have e : singles (basisRow ∘ w) π = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [posAt_index,basisRow,hi]
  simp [integrand,e]

#print axioms ThermalWords.extend_contact
#print axioms ThermalWords.top_repeat

end ThermalWords
end
