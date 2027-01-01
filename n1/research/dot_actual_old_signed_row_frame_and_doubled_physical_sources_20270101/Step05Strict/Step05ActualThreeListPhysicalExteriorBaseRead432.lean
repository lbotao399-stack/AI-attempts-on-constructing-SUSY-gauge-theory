import Step05ActualLiteralPhysicalWickPathRead432

/-! Exact independent source evaluator on the three actual input
exterior polynomials, attached to literal original positive
path matrices. It equals the original actualPathWickRead for
each literal threeListKey, hence permits exact basis changes
inside a source side. This does not identify the separately
absent actualThreeListBranchWord/Key definitions; it constructs
a direct exact replacement before complete branch expansion. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851 XuGap.ActualPathMatrixWickRead851
  XuGap.ActualWickGeneratedBase851 XuGap.ActualRecordPathAssignments851
  XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {f c:Type}[Fintype f][Fintype c][DecidableEq f][LinearOrder (SignedSlot c)]

def actualThreeListPhysicalOpenVector432
    (O:PathMatrix (ActualSlots f) (SignedSlot c))(i:ActualSlots f):
    SignedSlot c→₀ℂ :=
  ∑j:SignedSlot c,signed O i j • signedBasis _ j

def actualThreeListPhysicalExteriorWick432
    (O:PathMatrix (ActualSlots f) (SignedSlot c))
    (A:PathMatrix (ActualSlots f) (ActualSlots f))(h:ℝ)
    (raw:ExteriorAlgebra ℂ (f→₀ℂ))
    (old comp:ExteriorAlgebra ℂ (SignedSlot f→₀ℂ)):
    ExteriorAlgebra ℂ (SignedSlot c→₀ℂ):=
  actualOpenTransfer (actualThreeListPhysicalOpenVector432 O)
    (actualThreeListExteriorInputWick432 (signed A) h raw old comp)

variable {n:ℕ}(key:Fin n↪ActualSlots f)
variable (O:PathMatrix (ActualSlots f) (SignedSlot c))
variable (A:PathMatrix (ActualSlots f) (ActualSlots f))
local notation "C"=>continuedPath actualSide A
local instance (i:Fin n):Fintype (OpenOccurrence key O i):=by
  letI : ∀ out:SignedSlot c,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  infer_instance
local instance (i j:Fin n):Fintype ((continuedPath actualSide A).Path (key i) (key j)):=(continuedPath actualSide A).finite (key i) (key j)

theorem actualThreeListPhysicalOpenKernel432:
    trueOpenKernel (openCoefficient key O) (fun _ p=>p.1)=
      actualThreeListPhysicalOpenVector432 O∘key:=by
  funext i
  unfold trueOpenKernel actualThreeListPhysicalOpenVector432
  simp only [Function.comp_apply]
  letI : ∀ out:SignedSlot c,Fintype (O.Path (key i) out):=fun out=>O.finite (key i) out
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j hj
  simp [openCoefficient,signed,Finset.sum_smul]

theorem actualThreeListPhysicalPairKernel432 (h:ℝ):
    truePairKernel (fun i j=>pairCoefficient key C i (key j)) h=
      fun i j=>actualThreeListFormalPair432 (signed A) h (key i) (key j):=by
  funext i j
  unfold truePairKernel actualThreeListFormalPair432
  rw [←Finset.sum_div,←continuedPath_signed]
  rfl

theorem actualThreeListPhysicalExteriorBaseRead432 (h:ℝ)(out:Finset (SignedSlot c)):
    actualPathWickRead key O C h out =
      actualOutputCoefficient out
        (actualOpenTransfer (actualThreeListPhysicalOpenVector432 O)
          (actualThreeListFormalWick432 (signed A) h ((List.finRange n).map key))) :=by
  unfold actualPathWickRead originalActualBaseRead actualThreeListFormalWick432
  rw [actualThreeListPhysicalOpenKernel432,actualThreeListPhysicalPairKernel432,
    actualWickOpenRelabel432]

theorem actualThreeListPhysicalExteriorWordsRead432
    (raw:List f)(old comp:List (SignedSlot f))
    (hr:raw.Nodup)(ho:old.Nodup)(hc:comp.Nodup)(h:ℝ)(out:Finset (SignedSlot c)):
    actualPathWickRead (actualThreeListKeyEmbedding432 raw old comp hr ho hc) O C h out =
      actualOutputCoefficient out (actualThreeListPhysicalExteriorWick432 O A h
        (actualWickSideExteriorWord432 raw) (actualWickSideExteriorWord432 old)
        (actualWickSideExteriorWord432 comp)):=by
  rw [actualThreeListPhysicalExteriorBaseRead432]
  unfold actualThreeListPhysicalExteriorWick432
  rw [actualThreeListExteriorInputWickWords432]
  congr 2
  simp [actualThreeListKeyEmbedding432,List.finRange,List.map_ofFn,Function.comp_def,List.ofFn_getElem]

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualThreeListPhysicalExteriorWordsRead432

