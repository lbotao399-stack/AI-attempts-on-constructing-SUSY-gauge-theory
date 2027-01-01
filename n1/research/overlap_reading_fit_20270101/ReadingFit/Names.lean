import ReadingFit.Roster
import ReadingFit.Letters
import LatticeDag.FreeLevel

/-! The same four-direction convention as the original field nodes. The sign of a derivative on the profile has no bearing on this filtration. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
namespace ReadingFit

open LatticeDag.FieldNodes

theorem original_order (a : Multi) : mass a = order a := by
  simp [mass,Fin.sum_univ_succ,order,Nat.add_assoc]

theorem original_list (a : Multi) : indices a = dirs a := rfl

theorem original_set (a : Multi) (n : ℕ) : a ∈ multi n ↔ 2 * mass a ≤ n := by
  rw [multi,Finset.mem_filter,← original_order]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro μ
  rw [Finset.mem_range]
  have y : a μ ≤ mass a :=
    Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ)
  omega

theorem underlying_weight (l : Word) (r : List ℕ) (a : Multi) :
    total r a l = curvature r + LatticeGap.wordWeight (l.map atom) + 2 * (dirs a).length := by
  rw [total,word_weight,← original_list,length_indices]

end ReadingFit

#print axioms ReadingFit.original_order
#print axioms ReadingFit.original_list
#print axioms ReadingFit.original_set
#print axioms ReadingFit.underlying_weight
