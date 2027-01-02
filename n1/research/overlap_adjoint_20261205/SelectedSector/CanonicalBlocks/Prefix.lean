import CanonicalBlocks.Reduction
import PhysicalKeys.State

/-! All mixed-pair orientations and every earlier list survive the local substitution. Apply the actual exterior transfer and coefficient map only after this signed identity. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851
variable {F S : Type} [DecidableEq F] [DecidableEq S]
    {c d : S → S → ℂ} {j : F × Bool ↪ S}
    (K : comparison c d j)
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
open ActualExteriorCoefficientRead851 ActualWickLetterWeight851

variable (p : List S) (prefix_ok : ∀ i ∈ p, ∀ t, c i t = d i t) (w : List (F × Bool))

include K prefix_ok in
theorem prefix_state :
    actualWickState (signedBasis S) (signedContraction S c) (p ++ w.map j) =
    ((reduce w).map fun u =>
      u.1 • actualWickState (signedBasis S) (signedContraction S d) (p ++ u.2.map j)).sum := by
  rw [← ops_state,ops_append,Module.End.mul_apply,prefix_same c d p prefix_ok]
  change ops d p (action c j w) = _
  rw [← reduction K,evaluate,map_list_sum,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [Function.comp_apply,map_smul,← ops_state,ops_append,Module.End.mul_apply]
  rfl

include K prefix_ok in
theorem prefix_output {V : Type} [AddCommGroup V] [Module ℂ V] (o : S → V) :
    recordsValue o c (actualWickRecords (p ++ w.map j)) =
    ((reduce w).map fun u =>
      u.1 • recordsValue o d (actualWickRecords (p ++ u.2.map j))).sum := by
  rw [← actualOccupiedOrderedWickOpen,prefix_state K p prefix_ok w,map_list_sum,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [Function.comp_apply,map_smul,actualOccupiedOrderedWickOpen]

include K prefix_ok in
theorem prefix_read {Y : Type} [LinearOrder Y] (O : S → List Y)
    (a : S → Y → ℂ) (y : Finset Y) :
    actualTableRead O a c (p ++ w.map j) y =
      ((reduce w).map fun u => u.1 * actualTableRead O a d (p ++ u.2.map j) y).sum := by
  rw [actualTableRead,prefix_state K p prefix_ok w,map_list_sum,map_list_sum,List.map_map,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  rw [Function.comp_apply,Function.comp_apply,map_smul,map_smul,smul_eq_mul]
  rfl

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.prefix_state
#print axioms XuGap.CanonicalBlocks.prefix_output
#print axioms XuGap.CanonicalBlocks.prefix_read
