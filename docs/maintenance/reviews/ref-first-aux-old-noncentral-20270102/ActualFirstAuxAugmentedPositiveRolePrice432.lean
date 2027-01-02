import ActualFirstAuxAugmentedOldSelectedFactor432
import Step05ActualSelectedPostWickNumericalDifference432
import ActualFirstAugmentedDivisor432
import ActualFirstRestrictedWickAllOutput432

/-! Actual positive role price on the enlarged component.
No old unaugmented physical component index is reused.
Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
variable {N M:ℕ+}{Z Old Seed K S Rat:Type}
 [Fintype Old][DecidableEq Old][DecidableEq Seed][DecidableEq K][DecidableEq S][DecidableEq Rat]
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
local instance : Fintype (ActualPostGraphKey Graph.shape):=by
  letI:∀i j:Slot M,Fintype (Graph.shape.Path i j):=Graph.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Log.shape):=by
  letI:∀i:Slot M,Fintype (Log.shape.Path i i):=fun i=>Log.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Log.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph.shape Log.shape Old→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset (S⊕Rat))
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (m n:ℕ)
local notation "MarkedBank"=>actualWickAugmentedBank Bank m
local notation "Aug"=>actualWickAugmentedBank MarkedBank n
variable (members:Finset(ActualSelectedGasKey Aug))(originalOrder:List Key)
local notation "keys"=>actualFirstAuxLocalBaseKeys432 Graph Log mult Bset Kset O m n members originalOrder
variable (Eval:Z→(Σe:Old,Fin (mult (.inl e)))→InheritedPhysicalExt N)(Sval:Z→S→ℂ)
variable (Kval:Z→K→InheritedPhysicalExt N)

def actualFirstAuxAugmentedExponentCount432 (e:ActualStageExponentKey Graph.shape Log.shape Old):ℕ:=by
  classical
  exact (Finset.univ.filter fun i:Fin(mult e)=>actualFirstAuxDoubleBaseKey432 Graph Log mult Bset Kset O m n
    (actualIncomingCopyKey mult Bset Kset O e i)∈members).card

/-- One original first incidence factorial at the actual
augmented local copy count. -/
def actualFirstAuxAugmentedDivisorPrice432:ℝ:=
  ∏e:ActualStageExponentKey Graph.shape Log.shape Old,
    ((actualFirstAuxAugmentedExponentCount432 Graph Log mult Bset Kset O m n members e).factorial:ℝ)⁻¹

/-- Actual original ordered post product and its positive
path price, computed on enlarged original-key projection. -/
def actualFirstAuxAugmentedPostPrice432(h:ℝ)(z:Z):ℝ:=
  (keys.map fun i=>‖actualPostWickScalar432 (Graph.at z) (Log.at z) mult Bset Kset O h
      (Graph.at z).coef (Log.at z).coef i‖*
    actualPostWickPhysicalWeight432 (Graph.at z) (Log.at z) mult Bset Kset O i).prod

def actualFirstAuxAugmentedPostProduct432(h:ℝ)(z:Z):GraphExt (Slot M):=
  (keys.map (actualSelectedPostWickOccurrence (Graph.at z) (Log.at z) mult Bset Kset O h)).prod

theorem actualFirstAuxAugmentedPostBound432(h:ℝ)(z:Z)
    (wD:XuGap.ActualThreeListCompleteWick851.weightGEOne (Graph.at z))
    (wS:XuGap.ActualThreeListCompleteWick851.weightGEOne (Log.at z)):
    actualExteriorL1 (actualFirstAuxAugmentedPostProduct432 Graph Log mult Bset Kset O m n members originalOrder h z)≤
      actualFirstAuxAugmentedPostPrice432 Graph Log mult Bset Kset O m n members originalOrder h z:=by
  unfold actualFirstAuxAugmentedPostProduct432 actualFirstAuxAugmentedPostPrice432
  generalize keys=l
  induction l with
  | nil=>simp [actualPostWickL1_one]
  | cons i l ih=>
    simp only [List.map_cons,List.prod_cons]
    have hsc:=actualPostWickShapeScalarExact432 (Graph.at z) (Log.at z) mult Bset Kset O h i
    have hword:=actualPostWickWordL1_le432 (Graph.at z) (Log.at z) mult Bset Kset O i
    have hwgt:=actualPostWickPhysicalWeightGE432 (Graph.at z) (Log.at z) mult Bset Kset O i wD wS
    have hi:actualExteriorL1 (actualSelectedPostWickOccurrence (Graph.at z) (Log.at z) mult Bset Kset O h i)≤
      ‖actualPostWickScalar432 (Graph.at z) (Log.at z) mult Bset Kset O h
        (Graph.at z).coef (Log.at z).coef i‖*actualPostWickPhysicalWeight432 (Graph.at z) (Log.at z) mult Bset Kset O i:=by
      rw [hsc,actualExteriorL1_smul']
      exact mul_le_mul_of_nonneg_left (hword.trans hwgt) (norm_nonneg _)
    exact (actualExteriorL1_mul_le _ _).trans
      (mul_le_mul hi ih (actualExteriorL1_nonneg _) ((actualExteriorL1_nonneg _).trans hi))

variable (raw:Z→Paper.Grassmann N)(comparison:Z→List(List (PhysicalComparisonTerm (Slot N))))

/-- Direct positive role price for the true augmented local
restriction, not a signed norm on the old component. -/
def actualFirstAuxAugmentedPositiveRolePrice432(h s p:ℝ)(z:Z):ℝ:=
  let ρ:=h*(s+2*(Real.sqrt p/h))
  actualFirstAuxAugmentedDivisorPrice432 Graph Log mult Bset Kset O m n members*
    actualFirstAuxAugmentedPostPrice432 Graph Log mult Bset Kset O m n members originalOrder h z*
      (actualInputExteriorRadius ρ (actualWholeRawCentered N (raw z))*
       (‖actualFirstAuxAugmentedOldFactorAlpha432 Graph Log mult Bset Kset O m n members originalOrder Sval z‖*
        ((actualFirstAuxAugmentedOldFactorFlist432 Graph Log mult Bset Kset O m n members originalOrder Eval Kval z).map
          (actualInputExteriorRadius h)).prod)*
       (((comparison z).map fun reg=>(reg.map (actualComparisonRawTermPrice432
          (ρ+1/(2*ρ)))).sum).prod))

end Step17Source.Occupied.Marked
