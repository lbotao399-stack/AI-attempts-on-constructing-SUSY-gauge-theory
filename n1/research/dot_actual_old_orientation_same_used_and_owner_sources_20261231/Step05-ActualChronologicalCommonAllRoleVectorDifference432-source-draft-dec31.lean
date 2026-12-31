import Step05ActualAllRoleAssignmentDifferenceVectorRebind432
import Step05ActualSelectedPostWickNumericalDifference432

/-! Actual common-label complete chronological vector with raw, old,
comparison, O/C and Graph/Log numerical changes together. Incidence
divisor is identical structural value; positive bound only once.
A harmless fixed factor two combines the two literal telescopes,
not two independent seed/marginal reserves. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators Matrix
variable {N M:ℕ+}
variable (D SLog:PathMatrix (Slot M) (Slot M))
local instance postGraphFinite432:Fintype (ActualPostGraphKey D):=by
  letI:∀p q:Slot M,Fintype (D.Path p q):=D.finite
  infer_instance
local instance closedScalarFinite432:Fintype (ActualClosedScalarKey SLog):=by
  letI:∀p:Slot M,Fintype (SLog.Path p p):=fun p=>SLog.finite p p
  infer_instance
local instance postGraphDecidable432:DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance closedScalarDecidable432:DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable {Old Seed K Optional:Type}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)(Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)

def actualChronologicalCommonAllRoleVector432
    (raw:Paper.Grassmann N)(old:InheritedPhysicalExt N)
    (comp:List (List (PhysicalComparisonTerm (Slot N))))
    (Op:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (Cp:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (o:∀i j,Op.Path i j→ℂ)(p:∀i j,Cp.Path i j→ℂ)
    (d:∀i j,D.Path i j→ℂ)(s:∀i j,SLog.Path i j→ℂ)(h:ℝ):GraphExt (Slot M):=
  actualLocalFirstExponentDivisor D SLog mult N M L cutN Bset Kset O read c •
    (actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h d s*
      actualCompleteCommonOCPhysicalSource432 raw old comp Op Cp o p h)

theorem actualChronologicalCommonAllRoleVector_exact432
    (raw:Paper.Grassmann N)(old:InheritedPhysicalExt N)
    (comp:List (List (PhysicalComparisonTerm (Slot N))))
    (Pplus J Pc Pminus P M0 Mc:PathMatrix (Slot N) (Slot N))
    (Ep:PathMatrix (Slot M) (Slot N))(Eh:PathMatrix (Slot N) (Slot M))(h:ℝ):
    let Op:=OriginalActualThreeListOpenPairPaths851.actualOpenPath Pplus J Pc Pminus P Ep Eh
    let Cp:=OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath Pplus J Pc Pminus P M0 Mc
    actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
      raw old comp Op Cp Op.coef Cp.coef D.coef SLog.coef h=
      actualLocalPostWickCoefficient D SLog mult N M L cutN Bset Kset O read c h
        (actualCompleteWeightedPhysicalPathSource raw old comp Pplus J Pc Pminus P M0 Mc Ep Eh h):=by
  dsimp only
  unfold actualChronologicalCommonAllRoleVector432 actualLocalPostWickCoefficient
  rw [actualPostWickNumericalProduct_exact432,actualCompleteCommonOCPhysicalSource_exact432]

private theorem actualFirstExteriorL1Add432 (U V:GraphExt (Slot M)):
    actualExteriorL1 (U+V)≤actualExteriorL1 U+actualExteriorL1 V:=by
  unfold actualExteriorL1
  simp_rw [map_add]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _=>norm_add_le _ _)

theorem actualChronologicalCommonAllRoleVectorDifference432
    (rawP rawM:Paper.Grassmann N)(oldP oldM:InheritedPhysicalExt N)
    (compP compM:List (List (PhysicalComparisonTerm (Slot N))))
    (Op:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
    (Cp:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
    (oP oM:∀i j,Op.Path i j→ℂ)(cP cM:∀i j,Cp.Path i j→ℂ)
    (dP dM:∀i j,D.Path i j→ℂ)(sP sM:∀i j,SLog.Path i j→ℂ)
    (h u Gp Gd Wm Wd:ℝ)(hh:0<h)(hu:0≤u)
    (hGp:0≤Gp)(hGd:0≤Gd)(hWm:0≤Wm)(hWd:0≤Wd)
    (bG:actualExteriorL1
      (actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h dP sP)≤Gp)
    (dG:u*actualExteriorL1
      (actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h dP sP-
       actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h dM sM)≤Gd)
    (bW:actualExteriorL1 (actualCompleteCommonOCPhysicalSource432
      rawM oldM compM Op Cp oM cM h)≤Wm)
    (dW:u*actualCompleteAllRolePhysicalAssignmentDifference432
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM h≤Wd):
    u*actualExteriorL1
      (actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
        rawP oldP compP Op Cp oP cP dP sP h-
       actualChronologicalCommonAllRoleVector432 D SLog mult L cutN Bset Kset O read c
        rawM oldM compM Op Cp oM cM dM sM h)≤
      ‖actualLocalFirstExponentDivisor D SLog mult N M L cutN Bset Kset O read c‖*
        (Gp*Wd+Gd*Wm):=by
  let G_P:=actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h dP sP
  let G_M:=actualPostWickNumericalProduct432 D SLog mult N M L cutN Bset Kset O read c h dM sM
  let W_P:=actualCompleteCommonOCPhysicalSource432 rawP oldP compP Op Cp oP cP h
  let W_M:=actualCompleteCommonOCPhysicalSource432 rawM oldM compM Op Cp oM cM h
  let α:=actualLocalFirstExponentDivisor D SLog mult N M L cutN Bset Kset O read c
  have hW:u*actualExteriorL1 (W_P-W_M)≤Wd:=
    (mul_le_mul_of_nonneg_left
      (actualCompleteCommonOCPhysicalSourceDifference432 rawP rawM oldP oldM compP compM
        Op Cp oP oM cP cM h hh) hu).trans dW
  change u*actualExteriorL1 (α • (G_P*W_P)-α • (G_M*W_M))≤_
  rw [←smul_sub,actualExteriorL1_smul',show G_P*W_P-G_M*W_M=
      G_P*(W_P-W_M)+(G_P-G_M)*W_M by noncomm_ring]
  calc
    _≤u*(‖α‖*(actualExteriorL1 (G_P*(W_P-W_M))+
      actualExteriorL1 ((G_P-G_M)*W_M))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (actualFirstExteriorL1Add432 _ _) (norm_nonneg _)) hu
    _≤u*(‖α‖*(actualExteriorL1 G_P*actualExteriorL1 (W_P-W_M)+
      actualExteriorL1 (G_P-G_M)*actualExteriorL1 W_M)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add (actualExteriorL1_mul_le _ _) (actualExteriorL1_mul_le _ _)) (norm_nonneg _)) hu
    _=‖α‖*(actualExteriorL1 G_P*(u*actualExteriorL1 (W_P-W_M))+
      (u*actualExteriorL1 (G_P-G_M))*actualExteriorL1 W_M):=by ring
    _≤_:=mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul bG hW (mul_nonneg hu (actualExteriorL1_nonneg _)) hGp)
        (mul_le_mul dG bW (actualExteriorL1_nonneg _) hGd)) (norm_nonneg _)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualChronologicalCommonAllRoleVectorDifference432
