import CanonicalBlocks.Letter

/-! Changing the contraction functional on one mode leaves an untouched suffix unchanged. An adjacent second letter produces exactly the difference of the two entries. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851 ActualWickCrossComponentSwap851
open ActualWickSeparateComponent851 ActualCanonicalOpenWord851 CliffordAlgebra
variable {S : Type} [DecidableEq S] (c : S → S → ℂ)

variable (d : S → S → ℂ)

theorem subtract_op (i : S) (x : space S) :
    op c i x - op d i x =
      contractLeft (Q := (0:QuadraticForm ℂ (S →₀ ℂ)))
        (signedContraction S c i - signedContraction S d i) x := by
  rw [op_apply,op_apply,actualApplyLetter,actualApplyLetter,map_sub,LinearMap.sub_apply]
  abel

theorem same_on (i : S) (w : List S) (h : ∀ j ∈ w, c i j = d i j) :
    op c i (ops d w 1) = op d i (ops d w 1) := by
  rw [← sub_eq_zero,subtract_op,ops_state,← actualThreeListWickRecords]
  apply actualContractWholeRecordZero
  intro j hj
  rw [LinearMap.sub_apply,actualSignedContractionRead,actualSignedContractionRead,h j hj,sub_self]

theorem correction (i j : S) (x : space S) (e : op c i x = op d i x) :
    op c i (op d j x) - op d i (op d j x) = (c i j - d i j) • x := by
  have z := subtract_op c d i x
  rw [e,sub_self] at z
  rw [subtract_op,op_apply,actualApplyLetter,map_add,contractLeft_ι_mul,
    contractLeft_comm (d' := signedContraction S d j),← z]
  rw [LinearMap.sub_apply,actualSignedContractionRead,actualSignedContractionRead]
  simp

theorem contact (i j : S) (w : List S)
    (h : ∀ t ∈ w, c i t = d i t) (g : ∀ t ∈ w, c j t = d j t) :
    ops c [i,j] (ops d w 1) =
      ops d (i::j::w) 1 + (c i j - d i j) • ops d w 1 := by
  change op c i (op c j (ops d w 1)) = op d i (op d j (ops d w 1)) + _
  rw [same_on c d j w g,add_comm,← sub_eq_iff_eq_add]
  exact correction c d i j _ (same_on c d i w h)

theorem prefix_same (w : List S) (h : ∀ i ∈ w, ∀ j, c i j = d i j) :
    ops c w = ops d w := by
  unfold ops
  apply congrArg List.prod
  refine List.map_congr_left fun i hi => ?_
  have e : signedContraction S c i = signedContraction S d i := by
    unfold signedContraction
    rw [show c i = d i from funext (h i hi)]
  apply LinearMap.ext
  intro x
  rw [op_apply,op_apply,actualApplyLetter,actualApplyLetter,e]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.subtract_op
#print axioms XuGap.CanonicalBlocks.same_on
#print axioms XuGap.CanonicalBlocks.correction
#print axioms XuGap.CanonicalBlocks.contact
#print axioms XuGap.CanonicalBlocks.prefix_same
