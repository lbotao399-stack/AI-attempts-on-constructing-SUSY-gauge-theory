import Step05ActualChronologicalCommonSelectedDelta432
import Step05ActualChronologicalAllRoleNumericRebind432

/-! Exact same-unmarked physical endpoint rebind: common delta is
the difference of the two original actual selected vectors, with
the same scalar and rare indicator. Complete O/C path equality
receipts required, not just identical dimensions or signed sums. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualExteriorCoefficientRead851 NativeSchwartz
open MeasureTheory Matrix
open scoped BigOperators Matrix ENNReal
variable {ι γ κ χ:Type}[Fintype ι][DecidableEq ι][Fintype γ][Fintype κ][Fintype χ]
local notation "Z" => (ι→ℝ)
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
variable {Old OwnerKey K0 Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq OwnerKey][DecidableEq K0][DecidableEq Optional]
variable (mult:ActualStageExponentKey D SLog Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset OwnerKey)(Kset:Finset K0)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)
variable (rawP rawM:Z→Paper.Grassmann N)(oldP oldM:Z→InheritedPhysicalExt N)
variable (compP compM:Z→List (List (PhysicalComparisonTerm (Slot N))))
variable (Op:PathMatrix (ActualSlots (Slot N)) (SignedSlot (Slot M)))
variable (Cp:PathMatrix (ActualSlots (Slot N)) (ActualSlots (Slot N)))
variable (oP oM:Z→∀i j,Op.Path i j→ℂ)(cP cM:Z→∀i j,Cp.Path i j→ℂ)
variable (dP dM:Z→∀i j,D.Path i j→ℂ)(sP sM:Z→∀i j,SLog.Path i j→ℂ)

variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))


theorem actualChronologicalSelectedDeltaEndpointRebind432
    (PplusP JP PcP PminusP PP M0P McP:ActualHeldPathFamily Z (Slot N) (Slot N))
    (EpP:ActualHeldPathFamily Z (Slot M) (Slot N))(EhP:ActualHeldPathFamily Z (Slot N) (Slot M))
    (PplusM JM PcM PminusM PM M0M McM:ActualHeldPathFamily Z (Slot N) (Slot N))
    (EpM:ActualHeldPathFamily Z (Slot M) (Slot N))(EhM:ActualHeldPathFamily Z (Slot N) (Slot M))
    (h:ℝ)(β:ℂ)(ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)(z:Z)
    (hOpP:{Op with coef:=oP z}=OriginalActualThreeListOpenPairPaths851.actualOpenPath
      (PplusP.at z) (JP.at z) (PcP.at z) (PminusP.at z) (PP.at z) (EpP.at z) (EhP.at z))
    (hCpP:{Cp with coef:=cP z}=OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath
      (PplusP.at z) (JP.at z) (PcP.at z) (PminusP.at z) (PP.at z) (M0P.at z) (McP.at z))
    (hOpM:{Op with coef:=oM z}=OriginalActualThreeListOpenPairPaths851.actualOpenPath
      (PplusM.at z) (JM.at z) (PcM.at z) (PminusM.at z) (PM.at z) (EpM.at z) (EhM.at z))
    (hCpM:{Cp with coef:=cM z}=OriginalActualThreeListOpenPairPaths851.actualContinuedPairPath
      (PplusM.at z) (JM.at z) (PcM.at z) (PminusM.at z) (PM.at z) (M0M.at z) (McM.at z)):
    let GP:ActualHeldPathFamily Z (Slot M) (Slot M):=⟨D,dP⟩
    let SP:ActualHeldPathFamily Z (Slot M) (Slot M):=⟨SLog,sP⟩
    let GM:ActualHeldPathFamily Z (Slot M) (Slot M):=⟨D,dM⟩
    let SM:ActualHeldPathFamily Z (Slot M) (Slot M):=⟨SLog,sM⟩
    actualChronologicalCommonSelectedDelta432 D SLog mult L cutN Bset Kset O read c
      rawP rawM oldP oldM compP compM Op Cp oP oM cP cM dP dM sP sM G V
      h β ratio score e R z=
      actualChronologicalSelectedVector GP SP mult L cutN Bset Kset O read c
        rawP oldP compP PplusP JP PcP PminusP PP M0P McP EpP EhP G V h β ratio score e R z-
      actualChronologicalSelectedVector GM SM mult L cutN Bset Kset O read c
        rawM oldM compM PplusM JM PcM PminusM PM M0M McM EpM EhM G V h β ratio score e R z:=by
  classical
  dsimp only
  unfold actualChronologicalCommonSelectedDelta432 actualChronologicalSelectedVector
  by_cases rare:∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2
  · simp only [if_pos rare]
    rw [←smul_sub]
    congr 1
    unfold actualChronologicalHeldW
    rw [actualChronologicalAllRoleNumericRebind432 D SLog mult L cutN Bset Kset O read c
        (rawP z) (oldP z) (compP z) Op Cp (oP z) (cP z) (dP z) (sP z)
          (PplusP.at z) (JP.at z) (PcP.at z) (PminusP.at z) (PP.at z) (M0P.at z) (McP.at z)
          (EpP.at z) (EhP.at z) hOpP hCpP h,
        actualChronologicalAllRoleNumericRebind432 D SLog mult L cutN Bset Kset O read c
        (rawM z) (oldM z) (compM z) Op Cp (oM z) (cM z) (dM z) (sM z)
          (PplusM.at z) (JM.at z) (PcM.at z) (PminusM.at z) (PM.at z) (M0M.at z) (McM.at z)
          (EpM.at z) (EhM.at z) hOpM hCpM h]
    rfl
  · simp [rare]

/-- A literal nonzero delta output witnesses at least one actual
endpoint live. This permits using the existing same unmarked
owner/ratio/score source on that endpoint; never infer both live. -/
theorem actualSelectedDeltaLiveEndpoint432
    (Dlt Vp Vm:GraphExt (Slot M))(he:Dlt=Vp-Vm)
    (hl:∃out:Finset (EndLabel (Slot M)),actualOutputCoefficient out Dlt≠0):
    (∃out:Finset (EndLabel (Slot M)),actualOutputCoefficient out Vp≠0) ∨
    (∃out:Finset (EndLabel (Slot M)),actualOutputCoefficient out Vm≠0):=by
  obtain ⟨out,hn⟩:=hl
  rw [he,map_sub] at hn
  by_cases hp:actualOutputCoefficient out Vp=0
  · right
    refine ⟨out,?_⟩
    intro hm
    exact hn (by rw [hp,hm,sub_zero])
  · exact Or.inl ⟨out,hp⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualChronologicalSelectedDeltaEndpointRebind432
