import Step05ActualWickExteriorSideLift432

/-! Exact trilinear exterior source for the original ordered three-list
Wick recursion. All three actual source alphabets have their own
alternating lift into formal Wick actions. Cross-side order is fixed:
raw, inherited, comparison acting on unit from right to left.
This is an explicit source evaluator, NOT an inferred definition of
the separately absent actualThreeListBranchWord/Key. -/
noncomputable section
namespace XuGap.ActualWickOrderedRecords851
open Step17Source.Occupied.HardTwo CliffordAlgebra
variable {σ S V:Type*}[DecidableEq σ][AddCommGroup V][Module ℂ V]

def actualWickSideExteriorWord432 (w:List σ):ExteriorAlgebra ℂ (σ→₀ℂ):=
  actualExteriorVectorWord432 (w.map (signedBasis σ))

theorem actualWickExteriorSideLiftWord432 (u:S→V)(d:S→Module.Dual ℂ V)(tag:σ→S)
    (h:∀ i j,d (tag i) (u (tag j))+d (tag j) (u (tag i))=0)
    (w:List σ)(l:List S):
    actualWickExteriorSideLift432 (u∘tag) (d∘tag) h
      (actualWickSideExteriorWord432 w) (actualWickState u d l)=
      actualWickState u d ((w.map tag)++l):=by
  induction w with
  | nil=>simp [actualWickSideExteriorWord432,actualExteriorVectorWord432]
  | cons i w ih=>
    change actualWickExteriorSideLift432 (u∘tag) (d∘tag) h
      (ExteriorAlgebra.ι ℂ (signedBasis σ i)*actualWickSideExteriorWord432 w)
      (actualWickState u d l) =
      actualWickState u d (tag i::(w.map tag)++l)
    rw [map_mul,Module.End.mul_apply,ih,actualWickExteriorSideLiftGenerator432]
    rfl

end XuGap.ActualWickOrderedRecords851

namespace Step17Source.Occupied.Marked
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851
variable {f:Type*}[DecidableEq f]
local notation "WickExt" => ExteriorAlgebra ℂ (ActualSlots f→₀ℂ)

def actualThreeListRawTag432 (i:f):ActualSlots f:=.inl i
def actualThreeListInheritedTag432 (i:SignedSlot f):ActualSlots f:=.inr (.inl i)
def actualThreeListComparisonTag432 (i:SignedSlot f):ActualSlots f:=.inr (.inr i)

def actualThreeListSideLift432 {σ:Type*}[DecidableEq σ]
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (tag:σ→ActualSlots f)(hs:∀ i j,actualSide (tag i)=actualSide (tag j)):
    ExteriorAlgebra ℂ (σ→₀ℂ)→ₐ[ℂ] Module.End ℂ WickExt:=
  actualWickExteriorSideLift432 (signedBasis _∘tag)
    (signedContraction _ (actualThreeListFormalPair432 c h)∘tag)
    (by intro i j; simp only [Function.comp_apply,actualSignedContractionRead];
        exact actualThreeListFormalPairSkew432 c h (tag i) (tag j) (hs i j))

def actualThreeListExteriorInputWick432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))
    (old comp:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):WickExt:=
  actualThreeListSideLift432 c h actualThreeListRawTag432 (fun _ _=>rfl) raw
    (actualThreeListSideLift432 c h actualThreeListInheritedTag432 (fun _ _=>rfl) old
      (actualThreeListSideLift432 c h actualThreeListComparisonTag432 (fun _ _=>rfl) comp 1))

theorem actualThreeListSideLiftWord432 {σ:Type*}[DecidableEq σ]
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (tag:σ→ActualSlots f)(hs:∀ i j,actualSide (tag i)=actualSide (tag j))
    (w:List σ)(l:List (ActualSlots f)):
    actualThreeListSideLift432 c h tag hs (actualWickSideExteriorWord432 w)
      (actualThreeListFormalWick432 c h l)=
      actualThreeListFormalWick432 c h ((w.map tag)++l) :=by
  unfold actualThreeListSideLift432 actualThreeListFormalWick432
  apply actualWickExteriorSideLiftWord432

theorem actualThreeListFormalWickNil432 (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ):
    actualThreeListFormalWick432 c h []=(1:WickExt):=rfl

theorem actualThreeListExteriorInputWickWords432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (raw:List f)(old comp:List (SignedSlot f)):
    actualThreeListExteriorInputWick432 c h
       (actualWickSideExteriorWord432 raw) (actualWickSideExteriorWord432 old)
       (actualWickSideExteriorWord432 comp) =
      actualThreeListFormalWick432 c h (threeListKey raw old comp):=by
  unfold actualThreeListExteriorInputWick432
  rw [←actualThreeListFormalWickNil432 c h,actualThreeListSideLiftWord432,
    actualThreeListSideLiftWord432,actualThreeListSideLiftWord432]
  simp [threeListKey,actualThreeListRawTag432,actualThreeListInheritedTag432,actualThreeListComparisonTag432,Function.comp_def,List.append_assoc]
  rfl

theorem actualThreeListExteriorInputWickAddRaw432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (a b:ExteriorAlgebra ℂ (f→₀ℂ))(old comp:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):
    actualThreeListExteriorInputWick432 c h (a+b) old comp =
      actualThreeListExteriorInputWick432 c h a old comp+
        actualThreeListExteriorInputWick432 c h b old comp:=by
  simp [actualThreeListExteriorInputWick432]

theorem actualThreeListExteriorInputWickAddOld432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))(a b comp:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):
    actualThreeListExteriorInputWick432 c h raw (a+b) comp =
      actualThreeListExteriorInputWick432 c h raw a comp+
        actualThreeListExteriorInputWick432 c h raw b comp:=by
  simp [actualThreeListExteriorInputWick432]

theorem actualThreeListExteriorInputWickAddComparison432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))(old a b:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):
    actualThreeListExteriorInputWick432 c h raw old (a+b) =
      actualThreeListExteriorInputWick432 c h raw old a+
        actualThreeListExteriorInputWick432 c h raw old b:=by
  simp [actualThreeListExteriorInputWick432]

theorem actualThreeListExteriorInputWickSMulRaw432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)(a:ℂ)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))(old comp:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):
    actualThreeListExteriorInputWick432 c h (a • raw) old comp =
      a • actualThreeListExteriorInputWick432 c h raw old comp:=by
  simp [actualThreeListExteriorInputWick432]

theorem actualThreeListExteriorInputWickSMulOld432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)(a:ℂ)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))(old comp:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):
    actualThreeListExteriorInputWick432 c h raw (a • old) comp =
      a • actualThreeListExteriorInputWick432 c h raw old comp:=by
  simp [actualThreeListExteriorInputWick432]

theorem actualThreeListExteriorInputWickSMulComparison432
    (c:ActualSlots f→ActualSlots f→ℂ)(h:ℝ)(a:ℂ)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))(old comp:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):
    actualThreeListExteriorInputWick432 c h raw old (a • comp) =
      a • actualThreeListExteriorInputWick432 c h raw old comp:=by
  simp [actualThreeListExteriorInputWick432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualThreeListExteriorInputWickWords432
#print axioms Step17Source.Occupied.Marked.actualThreeListExteriorInputWickAddRaw432
#print axioms Step17Source.Occupied.Marked.actualThreeListExteriorInputWickAddOld432
#print axioms Step17Source.Occupied.Marked.actualThreeListExteriorInputWickAddComparison432

#print axioms Step17Source.Occupied.Marked.actualThreeListExteriorInputWickSMulRaw432
#print axioms Step17Source.Occupied.Marked.actualThreeListExteriorInputWickSMulOld432
#print axioms Step17Source.Occupied.Marked.actualThreeListExteriorInputWickSMulComparison432
