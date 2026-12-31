import ThermalWords.RepeatedSlot
import XuGap.ActualU2SourceRank

/-! Multilinearity in the final pair and covariance under a basis change fixing all previous rows. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {a z : ℂ}
open XuGap.ActualU2SourceRank

def endRow (M X : Kernel N) (w : Fin k → Fin N) (b : Fin N) :=
  orderedWord N (k+2) M (appendRows (basisRow ∘ w) (basisRow b) (X b))

theorem endRow_rotate (M X : Kernel N) (h : fixedSlots w b T) :
    endRow (Tᵀ*M*T) (X*T) w b = T.det * endRow M X w b := by
  unfold endRow
  rw [← orderedWord_all_rank_congr]
  congr 1
  funext l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · have q : ¬ available w b (w i) := fun g => g.2 i rfl
    simp [appendRows,fixed_basis h q]
  · have q : ¬ available w b b := fun g => g.1 rfl
    fin_cases i
    · simp [appendRows,fixed_basis h q]
    · simp [appendRows]
      rfl

variable [NeZero N]

theorem endRow_sum (M X : Kernel N) (w : Fin k → Fin N) (b : Fin N) :
    endRow M X w b = ∑ j, X b j * value M (Fin.addCases w ![b,j]) := by
  rw [endRow,last_row]
  simp_rw [extend_value]

theorem endRow_self (s : Skew M) (hb : ∀ l, w l ≠ b) :
    endRow M M w b = value M w := by
  rw [endRow_sum,extend_contact M s w b hb]

theorem endRow_sub (M X D : Kernel N) (w : Fin k → Fin N) (b : Fin N) :
    endRow M (X-D) w b = endRow M X w b - endRow M D w b := by
  simp only [endRow_sum,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem endRow_single (M : Kernel N) {p : Fin N}
    (a : ∀ j, j ≠ p → available w b j → X b j = 0) :
    endRow M X w b = X b p * value M (Fin.addCases w ![b,p]) := by
  rw [endRow_sum,Finset.sum_eq_single p]
  · intro j _ hj
    by_cases g : Injective (Fin.addCases w ![b,j])
    · rw [a j hj (append_available g),zero_mul]
    · rw [repeated_value _ _ g,mul_zero]
  · simp

#print axioms ThermalWords.endRow
#print axioms ThermalWords.endRow_rotate
#print axioms ThermalWords.endRow_sum
#print axioms ThermalWords.endRow_self
#print axioms ThermalWords.endRow_sub
#print axioms ThermalWords.endRow_single

end ThermalWords
end
