import ActualOldInheritedChosenProvenanceCharge432
import ActualOldWholeComparisonCanonicalCharge432
import ActualOldLaterInheritedKeyCharge432
import ActualOldLaterSelectedProvenanceDirectRead432

/-! Literal current complete chosen provenance read has the
physical output signed mod4 charge of its original external marks. This is
before aggregation: every admitted numbered term retains the
original own E/K parity, original whole unmarked comparison
neutral word, actual selected graph/log neutral product, and true
Wick removal of pairs. No assumption that arbitrary callbacks
are even. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 Step17Source.Occupied.HardTwo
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


/-- Actual later no-birth roster comprises the true canonical sorted
A/C inherited and comparison keys. literal key charge supplied by its exact
sorted labeled roster, not a numerical covariance premise. -/
theorem actualOldLaterProvenanceAssignedCharge432
    (odd:Mark→Bool)(q:Mark→ZMod 4)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (bs:List (Basis×Basis))(z:Chart)
    (hPrior:∀F∈roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs z)),
      actualOldMarkedBankGrade432 q actualOldSignedCharge432 F)
    (hComp:((Lw.raw j).map actualOldSignedCharge432).sum=0)
    (hPost:actualOldExteriorCharge432 actualOldSignedCharge432 0 (V z))
    (hPlus:∀i j,actualOldNativeChiralSide432 i=false→∀p:(W z).Pplus.bank.Path i j,(W z).Pplus.bank.coef i j p=0)
    (hMinus:∀i j,actualOldNativeChiralSide432 i=true→∀p:(W z).Pminus.bank.Path i j,(W z).Pminus.bank.coef i j p=0)
    (hn:actualOldLaterProvenanceAssignedRead432 D SLog mult roles W0 W agree ho hc Lw T
      odd h divisor V I cs out j A C d bs z≠0):
    ∑i∈out,actualOldSignedCharge432 i=∑i∈I,q i:=by
  classical
  let w:=roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs z))
  let x:=actualOldInheritedChosenProvenance432 odd w I cs A bs
  let c:=actualOutputCoefficient C ((Lw.word j z).term.1 •
    actualComparisonCanonicalSymbol (Lw.word j z).term.2)
  have hx:x≠0:=by
    intro hz
    exact hn (by simp [actualOldLaterProvenanceAssignedRead432,
      actualOldLaterProvenanceAssignedScalar432,w,x,hz])
  have hc0:c≠0:=by
    intro hz
    exact hn (by simp [actualOldLaterProvenanceAssignedRead432,
      actualOldLaterProvenanceAssignedScalar432,c,hz])
  have hA:=actualOldInheritedChosenProvenanceCharge432 odd q w I cs A bs hPrior hx
  have hc1:actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))≠0:=by
    intro hz
    apply hc0
    simp [c,map_smul,smul_eq_mul,Lw.rawEq,hz]
  have hC:=actualOldWholeComparisonCanonicalCharge432 (Lw.raw j) C hc1
  have hC0:(∑i∈C,actualOldSignedCharge432 i)=0:=hC.trans hComp
  have hp:actualOldExteriorCharge432 actualOldSignedCharge432 (∑i∈I,q i)
    (actualPathAssignmentVector (actualOldLaterInheritedThreeListKey432 A C)
      (actualOldResolvedOpen432 N M (W z)).bank (actualOldResolvedPair432 N M (W z)).bank h
      (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
        (ho z) (hc z) d)):=by
    intro out hn
    rw [actualPathAssignmentVector_coeff] at hn
    have he:=actualOldNativeSelectedAssignmentCharge432 (W z) hPlus hMinus
      (actualOldLaterInheritedThreeListKey432 A C)
      (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
        (ho z) (hc z) d) h out hn
    rw [actualOldLaterInheritedKeyCharge432 A C,hA,hC0,add_zero] at he
    exact he
  have hProd:=actualOldExteriorChargeMul432 actualOldSignedCharge432 0 (∑i∈I,q i) _ _ hPost hp
  have hout:=actualOldExteriorChargeSmul432 actualOldSignedCharge432 _ _ _
    hProd out hn
  simpa using hout

theorem actualOldLaterSelectedProvenanceCharge432
    (odd:Mark→Bool)(q:Mark→ZMod 4)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart)
    (hPrior:∀j A C d bs,∀F∈roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs z)),
      actualOldMarkedBankGrade432 q actualOldSignedCharge432 F)
    (hComp:∀j,((Lw.raw j).map actualOldSignedCharge432).sum=0)
    (hPost:actualOldExteriorCharge432 actualOldSignedCharge432 0 (V z))
    (hPlus:∀i j,actualOldNativeChiralSide432 i=false→∀p:(W z).Pplus.bank.Path i j,(W z).Pplus.bank.coef i j p=0)
    (hMinus:∀i j,actualOldNativeChiralSide432 i=true→∀p:(W z).Pminus.bank.Path i j,(W z).Pminus.bank.coef i j p=0)
    (hn:actualOldLaterSelectedProvenanceDirectRead432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed odd h divisor V I cs out z≠0):
    ∑i∈out,actualOldSignedCharge432 i=∑i∈I,q i:=by
  classical
  by_contra hp
  apply hn
  unfold actualOldLaterSelectedProvenanceDirectRead432
  apply Finset.sum_eq_zero;intro j _
  apply Finset.sum_eq_zero;intro A _
  apply Finset.sum_eq_zero;intro C _
  apply Finset.sum_eq_zero;intro d _
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨bs,hbs,rfl⟩:=List.mem_map.mp hx
  split
  · by_contra he
    exact hp (actualOldLaterProvenanceAssignedCharge432 D SLog mult roles W0 W agree ho hc Lw T
      odd q h divisor V I cs out j A C d bs z (hPrior j A C d bs) (hComp j) hPost hPlus hMinus he)
  · rfl

end
end Step17Source.Occupied.Marked
