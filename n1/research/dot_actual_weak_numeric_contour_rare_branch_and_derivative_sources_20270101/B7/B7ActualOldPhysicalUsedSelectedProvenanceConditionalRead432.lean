import B7ActualOldFullSelectedProvenanceReadAgreement432
import ActualOldLaterSelectedProvenanceConditionalRaw432
import B7ActualOldPhysicalUsedCrossCompletionMarginal432
import B7ActualOldChosenPriorProvenanceNumericRead432
import B7ActualOldCrossTransportedAssignmentVectorRead432

/-! Same actual full selected provenance coefficient on the real
cross-completion Used marginal. Use native complete finite
chosen prior and assignment read, exact same complex Gaussian
coordinate permutation, and genuine local scalar Weight.
No outer integration here. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles:List Role)
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
local instance (A C:Basis):
    Fintype (ActualOldLaterInheritedWickAssignment432 W0 A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))


variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)



variable (T:∀j:Fin Lw.count,∀A C:Basis,
    ActualOldLaterInheritedWickAssignment432 W0 A C→List (Basis×Basis)→Chart→Prior)
variable (pAllowed:Finset Mark→List (Finset Mark×Finset Mark)→
    ∀j:Fin Lw.count,∀A C:Basis,ActualOldLaterInheritedWickAssignment432 W0 A C→
      List (Basis×Basis)→Bool)


open XuGap.ActualWickGeneratedBase851


/-- Both global active subtypes complete the SAME actual
selected physical raw+explicit-Z operands. Both genuine
chart embeddings map that physical Used index into the
common finite selected path/whole-provenance chart. The
global w/rows may differ off true read support. -/
open Step17Source.Occupied.HardTwo XuGap.Sprint19 XuGap.ActualGeneratedSeedGeometry851
open Matrix MeasureTheory
variable (L:ℕ)(r:ℝ)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {S1 S2 RR:Type}[Fintype S1][Fintype S2][Fintype RR]
variable (sites1:S1→Finset (NativeSite M.val))(sites2:S2→Finset (NativeSite M.val))
variable (tree1 tree2:Link N.val→Bool)
local notation "Act1"=>ActualOldOrdinaryActiveCol432 N M L sites1 r tree1
local notation "Act2"=>ActualOldOrdinaryActiveCol432 N M L sites2 r tree2
local notation "w1"=>actualOldOrdinaryNativeWindows432 N M L sites1 r tree1
local notation "w2"=>actualOldOrdinaryNativeWindows432 N M L sites2 r tree2
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable (Sraw:Finset (Link N.val))(Zphysical:Finset Col)
variable (hActive:∀q∈actualOldPhysicalUsedOperand432 N Sraw Zphysical,
  actualActiveLink sites1 L r tree1 q.1=actualActiveLink sites2 L r tree2 q.1)
local notation "J"=> ↥(actualOldPhysicalUsedCommon432 N M L r sites1 tree1 Sraw Zphysical)
local notation "e1"=>actualOldPhysicalUsedEmbedLeft432 N M L r sites1 tree1 Sraw Zphysical
local notation "e2"=>actualOldPhysicalUsedEmbedRight432 N M L r sites1 sites2 tree1 tree2 Sraw Zphysical hActive
local notation "Z1"=>Finset.univ.filter fun k:Act1=>k.val∈Zphysical
local notation "Z2"=>Finset.univ.filter fun k:Act2=>k.val∈Zphysical
local notation "U1"=>actualOldComponentCoordinates432 w1 Sraw Z1
local notation "U2"=>actualOldComponentCoordinates432 w2 Sraw Z2
local notation "E1"=>actualOldPhysicalUsedLeftEquiv432 N M L r sites1 tree1 Sraw Zphysical
local notation "E2"=>actualOldPhysicalUsedRightEquiv432 N M L r sites1 sites2 tree1 tree2 Sraw Zphysical hActive
variable (Arows Prows:Rows Col RR)
variable (hCovEq:∀i j:J,w1.cov Arows (e1 i) (e1 j)=w2.cov Prows (e2 i) (e2 j))
variable (y:ℝ)(β:ℂ)(hβ:0<β.re)
variable (h1:(actualHeldLocalPrecision w1 Arows U1 y).PosDef)
variable (h2:(actualHeldLocalPrecision w2 Prows U2 y).PosDef)
variable (chart1:(U1→ℝ)→Chart)(chart2:(U2→ℝ)→Chart)
local notation "v1" z=>chart1 (z∘E1.symm)
local notation "v2" z=>chart2 (z∘E2.symm)
variable (Weight1:(U1→ℝ)→ℂ)(Weight2:(U2→ℝ)→ℂ)
variable (hWeight:∀z:J→ℝ,Weight1 (z∘E1.symm)=Weight2 (z∘E2.symm))

/-- The actual same selected component and one cs have
exactly the same raw conditional coefficient after physical
coordinate reindex. All surviving assignments share the
same original structural selected roster and both masks.
Only their actual chosen prior/output/word/O/C coefficients
must coincide on complete physical reads, not dense global
matrices. The remaining scalar Weight is the genuine
local whole owner product, ratio/base and chosen score.
No additional integration has occurred. -/
theorem actualOldPhysicalUsedSelectedProvenanceConditionalReadEq432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)
    (hDiv:∀z:J→ℝ,divisor (v1 z)=divisor (v2 z))
    (hPost:∀z:J→ℝ,V (v1 z)=V (v2 z))
    (hTerm:∀z j,(Lw.word j (v1 z)).term=(Lw.word j (v2 z)).term)
    (hPrior:∀z j A C d bs,allowed I cs j A C d && pAllowed I cs j A C d bs=true→
      actualOldChosenPriorReadAgreement432
        (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs (v1 z))))
        (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs (v2 z)))) cs bs)
    (hAssigned:∀z j A C d bs,allowed I cs j A C d && pAllowed I cs j A C d bs=true→
      ∀i,actualAssignedCoeffAgree432
        (actualPhysicalOpenPullCoeff432 (actualOldLaterInheritedThreeListKey432 A C) (ho (v1 z)))
        (actualPhysicalOpenPullCoeff432 (actualOldLaterInheritedThreeListKey432 A C) (ho (v2 z)))
        (actualPhysicalPairPullCoeff432 (actualOldLaterInheritedThreeListKey432 A C) (hc (v1 z)))
        (actualPhysicalPairPullCoeff432 (actualOldLaterInheritedThreeListKey432 A C) (hc (v2 z))) i (d i)):
    actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed
      w1 Arows Sraw Z1 odd h y β divisor V chart1 Weight1 I cs out=
    actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed
      w2 Prows Sraw Z2 odd h y β divisor V chart2 Weight2 I cs out:=by
  unfold actualOldLaterProvenanceConditional432 actualOldNextUsedBasisIntegral432
  apply actualOldPhysicalUsedConditionalIntegralReadEq432 N M L r sites1 sites2 tree1 tree2
    Sraw Zphysical hActive Arows Prows hCovEq y h1 h2 β hβ
  intro z
  rw [hWeight z]
  congr 1
  exact actualOldFullSelectedProvenanceReadFromChosen432 D SLog mult roles W0 W agree ho hc Lw
    allowed T pAllowed odd h divisor V I cs out (v1 z) (v2 z)
    (hDiv z) (hPost z) (hTerm z) (hPrior z) (hAssigned z)

end
end Step17Source.Occupied.Marked
