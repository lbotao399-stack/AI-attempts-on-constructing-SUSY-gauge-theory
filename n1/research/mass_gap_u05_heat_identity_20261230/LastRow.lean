import ThermalWords.ExteriorRows

/-! Linearity of the appended source in the actual ordered normalization, at every degree. -/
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

def value (w : Fin k → Fin N) := orderedWord N k M (basisRow ∘ w)

theorem last_row (f : Rows N k) (u v : Row N) :
    orderedWord N (k+2) M (appendRows f u v) =
      ∑ j, v j * orderedWord N (k+2) M (appendRows f u (basisRow j)) := by
  by_cases t : k+2 ≤ N ∧ (N-(k+2))%2 = 0
  · let r := (N-(k+2))/2
    have hr : k+2+2*r = N := by dsimp [r]; omega
    simp_rw [ordered_balance M _ hr]
    simp only [← mul_div_assoc,← Finset.sum_div,alternate,integrand,append_product,Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [basisRow,mul_comm,mul_left_comm,mul_assoc]
  · simp [word_empty_degree M _ t]

omit [NeZero N] in
theorem extend_value (w : Fin k → Fin N) (b j : Fin N) :
    value M (Fin.addCases w ![b,j]) =
      orderedWord N (k+2) M (appendRows (basisRow ∘ w) (basisRow b) (basisRow j)) := by
  unfold value
  congr 1
  funext i
  refine Fin.addCases (fun t => ?_) (fun t => ?_) i
  · simp [appendRows]
  · fin_cases t <;> simp [appendRows]

#print axioms ThermalWords.value
#print axioms ThermalWords.last_row
#print axioms ThermalWords.extend_value

end ThermalWords
end
