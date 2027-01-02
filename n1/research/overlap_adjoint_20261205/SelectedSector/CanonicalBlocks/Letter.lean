import PhysicalKeys.Exchange

/-! The full anticommutator acts by the sum of the two ordered contractions. It need not vanish at a repeated comparison coordinate. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open ActualWickOrderedRecords851 ActualWickCrossComponentSwap851
open ActualWickSeparateComponent851 ActualCanonicalOpenWord851 CliffordAlgebra
variable {S : Type} [DecidableEq S] (c : S → S → ℂ)

abbrev space (S : Type) := ExteriorAlgebra ℂ (S →₀ ℂ)

def op (i : S) : Module.End ℂ (space S) where
  toFun := actualApplyLetter (signedBasis S) (signedContraction S c) i
  map_add' x y := by simp only [actualApplyLetter,mul_add,map_add]; abel
  map_smul' a x := actualApplyLetterSMul _ _ _ _ _

theorem op_apply (i : S) (x : space S) :
    op c i x = actualApplyLetter (signedBasis S) (signedContraction S c) i x := rfl

def ops (w : List S) : Module.End ℂ (space S) := (w.map (op c)).prod

theorem ops_nil : ops c [] = 1 := rfl

theorem ops_cons (i : S) (w : List S) : ops c (i::w) = op c i * ops c w := rfl

theorem ops_append (p r : List S) : ops c (p++r) = ops c p * ops c r := by
  rw [ops,List.map_append,List.prod_append]
  rfl

theorem ops_state (w : List S) :
    ops c w 1 = actualWickState (signedBasis S) (signedContraction S c) w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [ops_cons,Module.End.mul_apply,ih]; rfl

theorem anti (i j : S) :
    op c i * op c j + op c j * op c i = (c i j + c j i) • (1 : Module.End ℂ (space S)) := by
  apply LinearMap.ext
  intro x
  have ex := actualExteriorSwap (signedBasis S) i j
  have e : ι (0:QuadraticForm ℂ (S →₀ ℂ)) (signedBasis S i) *
      (ι (0:QuadraticForm ℂ (S →₀ ℂ)) (signedBasis S j) * x) =
      -(ι (0:QuadraticForm ℂ (S →₀ ℂ)) (signedBasis S j) *
        (ι (0:QuadraticForm ℂ (S →₀ ℂ)) (signedBasis S i) * x)) := by
    rw [← mul_assoc,ex,neg_mul,mul_assoc]
  simp only [LinearMap.add_apply,Module.End.mul_apply,op_apply,actualApplyLetter,
    map_add,contractLeft_ι_mul,actualSignedContractionRead,LinearMap.smul_apply,
    Module.End.one_apply,add_smul]
  rw [e,contractLeft_comm (d := signedContraction S c i) (d' := signedContraction S c j)]
  abel

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.space
#print axioms XuGap.CanonicalBlocks.op
#print axioms XuGap.CanonicalBlocks.op_apply
#print axioms XuGap.CanonicalBlocks.ops
#print axioms XuGap.CanonicalBlocks.ops_nil
#print axioms XuGap.CanonicalBlocks.ops_cons
#print axioms XuGap.CanonicalBlocks.ops_append
#print axioms XuGap.CanonicalBlocks.ops_state
#print axioms XuGap.CanonicalBlocks.anti
