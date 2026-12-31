import OriginalActualWickDecorationLists851
import OriginalActualWickCoefficientRead851
import OriginalActualGeneratedPathRow851
import Mathlib.Tactic

/-! Complete actual per-slot path expansion of a single ordered
physical Wick record. Every slot has all open occurrences, every
target-key/pair occurrence and one accept. One original physical
decoration selects the matching subset in the dependent product
of true path choices. No arbitrary coefficient other than the
literal original open/pair kernels. -/
namespace XuGap.ActualRecordPathAssignments851
open ActualWickOrderedRecords851 ActualWickRecordCoverage851 ActualWickRecordDecoration851
 ActualWickUniqueness851 ActualWickDecorationLists851 ActualGeneratedPathRow851
 ActualOrderedPathProduct851 ActualExteriorCoefficientRead851
 XuGap.MagneticGrid CliffordAlgebra
noncomputable section
open scoped BigOperators
variable {n:ℕ}{Out:Type}[LinearOrder Out]
variable {O:Fin n→Type}[∀i,Fintype (O i)]
variable {P:(i:Fin n)→Fin n→Type}[∀i j,Fintype (P i j)]
local notation "V" => (Out→₀ℂ)
local notation "Ext" => ExteriorAlgebra ℂ V
abbrev SlotChoice (i:Fin n):Type:= PathChoice (O:=O i) (P:=P i)

def generatedSlotDecoration (i:Fin n)(d:SlotChoice (O:=O) (P:=P) i):ActualJoinedDecoration432 (Fin n):=
  actualChoiceDecoration851 (actualPathChoiceKey d)

def assignedOpenVector (a:∀i,O i→ℂ)(target:∀i,O i→Out)(i:Fin n):
    SlotChoice (O:=O) (P:=P) i→V
  | .inl p=>a i p • signedBasis Out (target i p)
  | _=>0

def assignedPairScalar (c:∀i j,P i j→ℂ)(h:ℝ)(i:Fin n):
    SlotChoice (O:=O) (P:=P) i→ℂ
  | .inr (.inl p)=>c i p.1 p.2/(h:ℂ)^2
  | _=>0

def assignedTrueKernel (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)(i:Fin n):
    SlotChoice (O:=O) (P:=P) i→Ext
  | .inl p=>ExteriorAlgebra.ι ℂ (a i p • signedBasis Out (target i p))
  | .inr (.inl p)=>algebraMap ℂ Ext (c i p.1 p.2/(h:ℂ)^2)
  | .inr (.inr _)=>1

def markedSlotValue (D:Fin n→ActualJoinedDecoration432 (Fin n))
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)(i:Fin n)
    (d:SlotChoice (O:=O) (P:=P) i):Ext:=by
  classical exact if D i=generatedSlotDecoration i d then assignedTrueKernel a c target h i d else 0

def trueOpenKernel (a:∀i,O i→ℂ)(target:∀i,O i→Out)(i:Fin n):V:=
  ∑p:O i,a i p • signedBasis Out (target i p)
def truePairKernel (c:∀i j,P i j→ℂ)(h:ℝ)(i j:Fin n):ℂ:=
  ∑p:P i j,c i j p/(h:ℂ)^2

theorem actualMaskedSlotSum (D:Fin n→ActualJoinedDecoration432 (Fin n))
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ)(i:Fin n):
    (∑ d:SlotChoice (O:=O) (P:=P) i,markedSlotValue D a c target h i d)=
      actualSlotKernel D (trueOpenKernel a target) (truePairKernel c h) i:=by
  classical
  cases hd:D i with
  | openSlot=>
    simp [SlotChoice,PathChoice,Fintype.sum_sum_type,markedSlotValue,
      generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,assignedTrueKernel,hd,
      actualSlotKernel,trueOpenKernel,map_sum]
  | accept=>
    simp [SlotChoice,PathChoice,Fintype.sum_sum_type,markedSlotValue,
      generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,assignedTrueKernel,hd,
      actualSlotKernel]
  | send j=>
    simp only [SlotChoice,PathChoice,Fintype.sum_sum_type,Fintype.sum_sigma,markedSlotValue,
      generatedSlotDecoration,actualPathChoiceKey,actualChoiceDecoration851,assignedTrueKernel,hd,
      actualSlotKernel,truePairKernel]
    simp only [ActualJoinedDecoration432.send.injEq,reduceCtorEq,if_false,Finset.sum_const_zero,zero_add,
      add_zero]
    rw [Finset.sum_eq_single j]
    · simp [map_sum]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

theorem actualOrderedProductList {A:Type*}[Semiring A](n:ℕ)(v:Fin n→A):
    actualOrderedProduct n v=(List.ofFn v).prod:=by
  induction n with
  | zero=>simp [actualOrderedProduct]
  | succ n ih=>
    simp only [actualOrderedProduct,List.ofFn_succ,List.prod_cons]
    rw [ih]

theorem actualOrderedProductFinRange {A:Type*}[Semiring A](n:ℕ)(v:Fin n→A):
    actualOrderedProduct n v=((List.finRange n).map v).prod:=by
  rw [actualOrderedProductList,List.finRange,List.map_ofFn]
  rfl

theorem actualWickRecordFullAssignmentExpansion (w:List (Fin n))(hw:w=List.finRange n)
    (ho:w.Pairwise (·<·))(t:WickRecord (Fin n))(ht:t∈actualWickRecords w)
    (a:∀i,O i→ℂ)(c:∀i j,P i j→ℂ)(target:∀i,O i→Out)(h:ℝ):
    evaluateRecord (trueOpenKernel a target) (truePairKernel c h) t=
      t.sign • ∑ d:∀i,SlotChoice (O:=O) (P:=P) i,
        actualOrderedProduct n (fun i=>markedSlotValue
           (actualRecordDecoration (Function.Embedding.refl _) t.pairs) a c target h i (d i)):=by
  rw [actualOrderedProductSum]
  simp_rw [actualMaskedSlotSum]
  rw [actualOrderedProductFinRange,←hw,←actualWickRecordSlotProduct w ho t ht]

end
end XuGap.ActualRecordPathAssignments851
#print axioms XuGap.ActualRecordPathAssignments851.actualMaskedSlotSum
#print axioms XuGap.ActualRecordPathAssignments851.actualOrderedProductList
#print axioms XuGap.ActualRecordPathAssignments851.actualOrderedProductFinRange
#print axioms XuGap.ActualRecordPathAssignments851.actualWickRecordFullAssignmentExpansion
