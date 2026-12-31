import Step05ActualChronologicalCommonAllRoleVectorDifference432

/-! Actual common structural Graph/Log and O/C bank numeric
rebind to each endpoint's original physical held source.
Requires exact complete path bank equality when used across
distinct original structural presentations, not signed sum only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
  OriginalActualThreeListOpenPairPaths851
open scoped BigOperators Matrix
variable {N M:ℕ+}
variable (D SLog:PathMatrix (Slot M) (Slot M))
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀p q:Slot M,Fintype (D.Path p q):=D.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:Slot M,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)(Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)

theorem actualPostWickNumericalProduct_rebind432 (h:ℝ)
    (d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ):
    actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h d s=
      actualLocalPostWickProduct {D with coef:=d} {SLog with coef:=s}
        mult N M L cutN Bset Kset O read c h:=by
  unfold actualPostWickNumericalProduct432 actualLocalPostWickProduct
  simp only [actualPostWickShapeScalarExact432]
  rfl

theorem actualLocalFirstExponentDivisor_rebind432
    (d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ):
    actualLocalFirstExponentDivisor {D with coef:=d} {SLog with coef:=s}
      mult N M L cutN Bset Kset O read c=
      actualLocalFirstExponentDivisor D SLog mult N M L cutN Bset Kset O read c:=by
  rfl

theorem actualChronologicalAllRoleNumericRebind432
    (raw:Paper.Grassmann N)(old:InheritedPhysicalExt N)
    (comp:List (List (PhysicalComparisonTerm (Slot N))))
    (Op:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (Cp:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (o:∀i j,Op.Path i j→ℂ)(p:∀i j,Cp.Path i j→ℂ)
    (d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ)
    (Pplus J Pc Pminus P M0 Mc:PathMatrix (Slot N) (Slot N))
    (Ep:PathMatrix (Slot M) (Slot N))(Eh:PathMatrix (Slot N) (Slot M))
    (hOp:{Op with coef:=o}=actualOpenPath Pplus J Pc Pminus P Ep Eh)
    (hCp:{Cp with coef:=p}=actualContinuedPairPath Pplus J Pc Pminus P M0 Mc)
    (h:ℝ):
    actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
      raw old comp Op Cp o p d s h=
      actualLocalPostWickCoefficient {D with coef:=d} {SLog with coef:=s}
        mult N M L cutN Bset Kset O read c h
        (actualCompleteWeightedPhysicalPathSource raw old comp Pplus J Pc Pminus P M0 Mc Ep Eh h):=by
  unfold actualChronologicalCommonAllRoleVector432 actualLocalPostWickCoefficient
  rw [actualPostWickNumericalProduct_rebind432,actualLocalFirstExponentDivisor_rebind432]
  unfold actualCompleteCommonOCPhysicalSource432 actualCompleteWeightedPhysicalPathSource
    actualBranchWeightedPathVector
  simp_rw [hOp,hCp]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualChronologicalAllRoleNumericRebind432
