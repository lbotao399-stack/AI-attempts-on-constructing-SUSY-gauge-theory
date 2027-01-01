import Step05ActualCompleteWeightedPhysicalAssignmentDifference432
import ActualChronologicalHeldPreSum432

/-! Same-chart literal chronological numerical primitive-bank
difference, once with real divisor/postwick prefactor and original
raw/old/comparison symbol. The entire assignment sum is bounded.
Changing other roles or structural shapes needs separate receipt. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators Matrix

variable {Z:Type} {N M:ℕ+}
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
-- These are the actual fixed label types, not path labels chosen
-- anew after seeing the integrated z.
local instance : Fintype (ActualPostGraphKey Graph.shape):=by
  letI:∀i j:Slot M,Fintype (Graph.shape.Path i j):=Graph.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey Log.shape):=by
  letI:∀i:Slot M,Fintype (Log.shape.Path i i):=fun i=>Log.shape.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey Graph.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey Log.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey Graph.shape Log.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)

variable (raw:Z→Paper.Grassmann N)(old:Z→InheritedPhysicalExt N)
variable (comparison:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Pplus J Pc Pminus P M0 Mc:ActualHeldPathFamily Z (Slot N) (Slot N))
variable (Ep:ActualHeldPathFamily Z (Slot M) (Slot N))
variable (Eh:ActualHeldPathFamily Z (Slot N) (Slot M))


local notation "OP(" z ")" => OriginalActualThreeListOpenPairPaths851.actualOpenPath
  (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (Ep.at z) (Eh.at z)
local notation "CP(" z ")" => OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath
  (Pplus.at z) (J.at z) (Pc.at z) (Pminus.at z) (P.at z) (M0.at z) (Mc.at z)

def actualChronologicalHeldAssignmentDifference432 (h:ℝ)(z:Z)
    (oP oM:∀i j,(OP(z)).Path i j→ℂ)
    (cP cM:∀i j,(CP(z)).Path i j→ℂ):ℝ:=
  ‖actualLocalFirstExponentDivisor (Graph.at z) (Log.at z)
    mult N M L cutN Bset Kset O read c‖*
  actualLocalPostWickPrice (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h*
  actualCompleteWeightedPhysicalAssignmentDifference432 (raw z) (old z) (comparison z)
    (OP(z)) (CP(z)) oP oM cP cM h

theorem actualChronologicalHeldAssignmentDifference_cap432 (h t s b:ℝ)(z:Z)
    (oP oM:∀i j,(OP(z)).Path i j→ℂ)
    (cP cM:∀i j,(CP(z)).Path i j→ℂ)
    (hh:0<h)(ht:1≤t)(hb:0<b)(hs:0≤s)
    (wD:XuGap.ActualThreeListCompleteWick851.weightGEOne (Graph.at z))
    (wS:XuGap.ActualThreeListCompleteWick851.weightGEOne (Log.at z))
    (hO:actualPhysicalPathDifferenceRow432 (OP(z)) oP oM t s)
    (hPair:actualPhysicalPathDifferenceRow432 (CP(z)) cP cM t b)
    (hOw:XuGap.ActualThreeListCompleteWick851.weightGEOne (OP(z)))
    (hPw:XuGap.ActualThreeListCompleteWick851.weightGEOne (CP(z))):
    t*actualChronologicalHeldAssignmentDifference432 Graph Log mult L cutN Bset Kset O read c
      raw old comparison Pplus J Pc Pminus P M0 Mc Ep Eh h z oP oM cP cM≤
    actualChronologicalHeldWPrice Graph Log mult L cutN Bset Kset O read c
      raw old comparison h s b z:=by
  unfold actualChronologicalHeldAssignmentDifference432 actualChronologicalHeldWPrice
  rw [show t*(‖actualLocalFirstExponentDivisor (Graph.at z) (Log.at z)
      mult N M L cutN Bset Kset O read c‖*
      actualLocalPostWickPrice (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h*
      actualCompleteWeightedPhysicalAssignmentDifference432 (raw z) (old z) (comparison z)
        (OP(z)) (CP(z)) oP oM cP cM h)=
      ‖actualLocalFirstExponentDivisor (Graph.at z) (Log.at z)
      mult N M L cutN Bset Kset O read c‖*
      actualLocalPostWickPrice (Graph.at z) (Log.at z) mult N M L cutN Bset Kset O read c h*
      (t*actualCompleteWeightedPhysicalAssignmentDifference432 (raw z) (old z) (comparison z)
        (OP(z)) (CP(z)) oP oM cP cM h) by ring]
  apply mul_le_mul_of_nonneg_left
  · exact actualCompleteWeightedPhysicalAssignmentDifference_cap432
      (raw z) (old z) (comparison z) (OP(z)) (CP(z)) oP oM cP cM h t s b hh ht hb hs hO hPair hOw hPw
  · apply mul_nonneg (norm_nonneg _)
    exact (actualExteriorL1_nonneg _).trans
      (actualLocalPostWickProduct_bound (Graph.at z) (Log.at z) mult
        N M L cutN Bset Kset O read c h wD wS)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualChronologicalHeldAssignmentDifference_cap432
