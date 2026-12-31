import BoundaryWords.Triangular

/-! A permutation which never moves a member of the occupied prefix forward fixes the entire prefix. -/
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
def front (h : k ≤ N) (a : Fin k) : Fin N := Fin.castLE h a

theorem front_val (h : k ≤ N) (a : Fin k) : (front h a).val = a.val := rfl

theorem fixes_front (h : k ≤ N) (π : SlotPerm N)
    (low : ∀ a : Fin k, (π (front h a)).val ≤ a.val) (a : Fin k) :
    π (front h a) = front h a := by
  induction e : a.val using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rcases (low a).eq_or_lt with z|z
    · exact Fin.ext z
    let b : Fin k := ⟨(π (front h a)).val, by omega⟩
    have w : π (front h a) = front h b := Fin.ext rfl
    have f := ih b.val (by exact z.trans_eq e) b rfl
    have r := π.injective (w.trans f.symm)
    have u : a.val = b.val := congrArg (@Fin.val N) r
    exact (Nat.lt_irrefl _ (lt_of_eq_of_lt u z)).elim

theorem front_pos [NeZero N] (h : k ≤ N) (a : Fin k) :
    posAt N a.val = front h a := Fin.ext (posAt_val (by omega))

#print axioms BoundaryWords.front
#print axioms BoundaryWords.front_val
#print axioms BoundaryWords.fixes_front
#print axioms BoundaryWords.front_pos

end BoundaryWords
end
