import OriginalActualWickCrossComponentSwap851
import OriginalActualWickSeparateComponent851

/-! Literal selected component decomposition of an ordered Wick word.
Physical nonlocal contractions need not vanish across components.
The selected no-cross record sum is represented by masking ONLY the
allowed pairs, and has exact exterior factorization. All cross sends
are retained in the other connected decorated components. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualWickOrderedRecords851 XuGap.ActualWickSeparateComponent851
open CliffordAlgebra
variable {S Owner V : Type*} [DecidableEq Owner]
  [AddCommGroup V] [Module ℂ V]

def actualComponentPair (owner : S→Owner) (c : S→S→ℂ) (i j : S) : ℂ :=
  if owner i=owner j then c i j else 0

def recordInternal (owner:S→Owner) (t:WickRecord S) : Prop :=
  ∀ p∈t.pairs,owner p.1=owner p.2

theorem actualMaskedPairProduct (owner : S→Owner) (c : S→S→ℂ)
    (ps : List (S×S)) :
    pairProduct (actualComponentPair owner c) ps =
      if ∀p∈ps,owner p.1=owner p.2 then pairProduct c ps else 0 := by
  classical
  induction ps with
  | nil=>simp [pairProduct]
  | cons p ps ih=>
    simp only [pairProduct,List.map_cons,List.prod_cons,←pairProduct,ih,
      List.forall_mem_cons,actualComponentPair]
    by_cases hp:owner p.1=owner p.2 <;> by_cases h:∀q∈ps,owner q.1=owner q.2 <;>
      simp [hp,h]

theorem actualMaskedRecord (owner : S→Owner) (u : S→V) (c : S→S→ℂ)
    (t : WickRecord S) :
    evaluateRecord u (actualComponentPair owner c) t =
      if recordInternal owner t then evaluateRecord u c t else 0 := by
  classical
  unfold evaluateRecord
  rw [actualMaskedPairProduct]
  by_cases h:recordInternal owner t <;> simp [recordInternal] at h <;>
    simp [h,recordInternal]

/-- Exact selected record sum; this is not a claim that full physical
kernel entries vanish across the selected partition. -/
theorem actualInternalRecordSum (owner : S→Owner) (u : S→V) (c : S→S→ℂ)
    (ts : List (WickRecord S)) :
    recordsValue u (actualComponentPair owner c) ts =
      ((ts.map fun t=>if recordInternal owner t then evaluateRecord u c t else 0)).sum := by
  classical
  simp only [recordsValue,actualMaskedRecord]

theorem actualSeparatedSelectedRecords [DecidableEq S]
    (owner : S→Owner) (u : S→V) (c : S→S→ℂ) (a b : List S) (A B : Owner)
    (hA:∀i∈a,owner i=A)(hB:∀j∈b,owner j=B)(hne:A≠B) :
    recordsValue u (actualComponentPair owner c) (actualWickRecords (a++b)) =
      recordsValue u (actualComponentPair owner c) (actualWickRecords a) *
        recordsValue u (actualComponentPair owner c) (actualWickRecords b) := by
  apply actualSeparatedPhysicalWickOutput
  intro i hi j hj
  simp [actualComponentPair,hA i hi,hB j hj,hne]

#print axioms actualMaskedPairProduct
#print axioms actualMaskedRecord
#print axioms actualInternalRecordSum
#print axioms actualSeparatedSelectedRecords
end Step17Source.Occupied.Marked
