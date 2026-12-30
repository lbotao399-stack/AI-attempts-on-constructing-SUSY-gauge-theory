import ActualMarkedCorrelation
import OriginalActualThreeListArgumentMatrices948
import OriginalActualWickRecordCoverage851

/-! Exact physical raw columns for the first list of the original
three-list receiver. No assumption that the old rectangular history
already holds for the altered target. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open Matrix Complex
open scoped Matrix BigOperators
open CliffordAlgebra
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2PhysicalTopFunctional XuGap.ActualU2OccupiedWardOperators
open XuGap.ActualU2ExteriorCAR
open Step17Source.Occupied.NativePair Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Step17Source.Bilinear
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851
variable (N : ℕ+)
abbrev SlotP := PairSlot (pairCount N.val)

def pairedMatrix (A : Op N.val) : Matrix (SlotP N) (SlotP N) ℂ :=
  A.submatrix (pairToSlot N.val) (pairToSlot N.val)

theorem paired_matrix_entry (A : Op N.val) (i j : SlotP N) :
    pairedMatrix N A i j = pairNative A (basisVec j) i := by
  rw [pairNative_apply]
  simp [pairedMatrix,basisVec,Pi.single_apply]

theorem pairedMatrix_mul (A B : Op N.val) :
    pairedMatrix N (A*B) = pairedMatrix N A * pairedMatrix N B :=
  (Matrix.submatrix_mul_equiv A B (pairToSlot N.val) (pairToSlot N.val) (pairToSlot N.val)).symm

/-- Exactly the physical creation column in the raw first list, with the
original P_+ J row orientation, not its negation. -/
theorem raw_creation_column (i : SlotP N) :
    (fun j => rawCreation (pairedMatrix N (chirPlus N)) (pairedMatrix N (J N)) j i) =
      if nativePlus N.val i.1 then pairSign i.2 • basisVec (partner i) else 0 := by
  funext j
  change (pairedMatrix N (chirPlus N) * pairedMatrix N (J N)) i j = _
  rw [←pairedMatrix_mul N,paired_matrix_entry N,pairNative_mul,LinearMap.comp_apply,
    pairNative_plus N,pairNative_J N]
  by_cases h : nativePlus N.val i.1=true
  · simp [plusProjection,h,pairJ,Pi.smul_apply]
    left
    by_cases e : j=partner i
    · simp [basisVec,e]
    · simp [basisVec,e,Ne.symm e]
  · simp [plusProjection,h]

theorem raw_removal_row (i : SlotP N) :
    (fun j => rawRemoval (pairedMatrix N (chirMinus N)) i j) =
      if nativePlus N.val i.1 then 0 else basisVec i := by
  funext j
  rw [rawRemoval,paired_matrix_entry N,pairNative_minus N]
  by_cases h : nativePlus N.val i.1=true
  · simp [minusProjection,plusProjection,h]
  · simp [minusProjection,plusProjection,h]
    by_cases e : j=i
    · simp [e]
    · simp [basisVec,e,Ne.symm e]

/-- Original raw first-list argument maps are the literal physical X
operator of the historical occupied model, for every projected input P.
This is the actual first-list input, not a claim about chosen M or E_p/E_h. -/
def rawListOperator (P : Matrix (SlotP N) (SlotP N) ℂ) (i : SlotP N) :
    PEnd (pairCount N.val) :=
  creation (fun j => actualCreation (pairedMatrix N (chirPlus N)) (pairedMatrix N (J N)) P j (.inl i)) +
    annihilation (dualOf (fun j => actualRemoval (pairedMatrix N (chirMinus N)) P (.inl i) j))

theorem rawListOperator_eq (P : Matrix (SlotP N) (SlotP N) ℂ) (i : SlotP N) :
    rawListOperator N P i = xLinear (nativePlus N.val) (basisVec i) := by
  unfold rawListOperator
  change creation (fun j=>rawCreation (pairedMatrix N (chirPlus N)) (pairedMatrix N (J N)) j i) +
    annihilation (dualOf (fun j=>rawRemoval (pairedMatrix N (chirMinus N)) i j)) = _
  rw [raw_creation_column,raw_removal_row,xLinear,linearOps_basis]
  by_cases h : nativePlus N.val i.1=true
  · simp [h,xOp,cOp,creation,annihilation]
    ext z
    simp
  · simp [h,xOp,aOp,dualOf_basis,creation,annihilation]

theorem actual_raw_list_word (P : Matrix (SlotP N) (SlotP N) ℂ) (w : List (SlotP N)) :
    xExterior (nativePlus N.val) (openProduct basisVec w) =
      (w.map (rawListOperator N P)).prod := by
  induction w with
  | nil => simp [openProduct]
  | cons i w ih =>
    rw [openProduct,map_mul]
    change xExterior (nativePlus N.val) (ExteriorAlgebra.ι ℂ (basisVec i)) *
      xExterior (nativePlus N.val) (openProduct basisVec w) = _
    rw [xExterior_generator,ih,←rawListOperator_eq N P]
    rfl

def markedRawOperator (P : Matrix (SlotP N) (SlotP N) ℂ) (m : Mark N) :
    PEnd (pairCount N.val) :=
  ∑ a,∑ b,∑ col : Fin 3,(originalCharge*chiralProjector m.2) a b •
    (rawListOperator N P (targetPairIndex N (m.1,a,col)) *
     rawListOperator N P (targetPairIndex N (m.1,b,col)))

theorem markedRawOperator_eq (P : Matrix (SlotP N) (SlotP N) ℂ) (m : Mark N) :
    markedRawOperator N P m = xExterior (nativePlus N.val) (plainMark N m) := by
  simp only [markedRawOperator,plainMark,map_sum,map_smul,map_mul,rawListOperator_eq,
    pairBasis,xExterior_generator]

/-- Whole joined top marked insertion in the literal chronological
raw-list operator representation of the existing original donor. -/
theorem actual_joined_marked_raw_input (P : Matrix (SlotP N) (SlotP N) ℂ)
    (l : List (Mark N)) :
    xExterior (nativePlus N.val) (plainMarkWord N l) =
      (l.map (markedRawOperator N P)).prod := by
  unfold plainMarkWord
  rw [map_list_prod,List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  exact (markedRawOperator_eq N P m).symm

/-- The physically occupied top source is exactly the original donor's
joined first-list input, specialized to the actual linked projection.
The same reference bra/ket and the complete marked word remain. -/
theorem actual_fock_marked_raw_read (U : Paper.GaugeField (N*2)) (L : Frame N)
    (l : List (Mark N)) :
    fockMarkedRead N L l =
      Complex.I^(2*l.length) *
        XuGap.ActualU2ActualParticleHoleWick.pairedReferenceBra (nativePlus N.val)
          (XuGap.ActualU2TopReferenceVacuum.pairedPlusEquiv (nativePlus N.val)
            (nativePlusEquiv N.val))
          (((l.map (markedRawOperator N (pairedMatrix N (occupiedLinked N U)))).prod)
            (XuGap.ActualU2PairedTopRecursion.pairWedge (pairedColumns N L))) := by
  unfold fockMarkedRead
  rw [actual_joined_marked_raw_input N (pairedMatrix N (occupiedLinked N U))]

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.paired_matrix_entry
#print axioms Step17Source.Occupied.Marked.pairedMatrix_mul
#print axioms Step17Source.Occupied.Marked.raw_creation_column
#print axioms Step17Source.Occupied.Marked.raw_removal_row
#print axioms Step17Source.Occupied.Marked.rawListOperator_eq
#print axioms Step17Source.Occupied.Marked.actual_raw_list_word
#print axioms Step17Source.Occupied.Marked.markedRawOperator_eq
#print axioms Step17Source.Occupied.Marked.actual_joined_marked_raw_input
#print axioms Step17Source.Occupied.Marked.actual_fock_marked_raw_read
