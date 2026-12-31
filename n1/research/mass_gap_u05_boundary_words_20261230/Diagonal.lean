import BoundaryWords.Prefix

/-! Factor all source slots at once in the triangular frame. Only the product on the diagonal remains. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open ThermalWords
variable {N k : ℕ} {M D T X : Kernel N} {w : Fin k → Fin N}
variable {i j b : Fin N} {r B : ℝ}
variable [NeZero N]

def lead (T : Kernel N) (w : Fin k → Fin N) (h : k ≤ N) := ∏ i, T (w i) (front h i)

theorem diagonal (h : k ≤ N) (t : Triangular T w) (π : SlotPerm N) :
    singles (fun a => T (w a)) π =
      lead T w h * singles (fun a => basisRow (front h a)) π := by
  simp only [singles,front_pos h]
  by_cases p : ∀ a : Fin k, (π (front h a)).val ≤ a.val
  · simp [fixes_front h π p,basisRow,lead]
  · push_neg at p
    obtain ⟨a,hp⟩ := p
    have q : front h a ≠ π (front h a) := fun e => (Nat.ne_of_lt hp) (congrArg Fin.val e)
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (t a _ hp)]
    symm
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    simp [basisRow,q]

def rowsEval (M T : Kernel N) (w : Fin k → Fin N) :=
  orderedWord N k M (fun a => T (w a))

theorem triangle_eval (h : k ≤ N) (t : Triangular T w) (M : Kernel N) :
    rowsEval M T w = lead T w h * value M (front h) := by
  by_cases p : k ≤ N ∧ (N-k)%2 = 0
  · have eq : k + 2*((N-k)/2) = N := by omega
    unfold rowsEval value
    rw [ordered_balance _ _ eq,ordered_balance _ _ eq,← mul_div_assoc]
    simp only [alternate,Finset.mul_sum,integrand,diagonal h t,Function.comp_def]
    refine congrArg (· / _) (Finset.sum_congr rfl fun π _ => ?_)
    ring
  · simp [rowsEval,value,orderedWord,NeZero.ne N,p]

#print axioms BoundaryWords.lead
#print axioms BoundaryWords.diagonal
#print axioms BoundaryWords.rowsEval
#print axioms BoundaryWords.triangle_eval

end BoundaryWords
end
