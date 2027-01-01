import ActualOldLaterSelectedProvenanceCharge432
import ActualOldLaterSelectedProvenanceConditionalRaw432

/-! Same actual one-used original complex Gaussian and
scalar Weight. A wrong mod-four charge coefficient is identically
zero on every permitted provenance chart, hence remains
zero under this exact current conditional integral. No
positivity or measure refitting. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open XuGap.Sprint19 Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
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


variable {I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link N.val×Fin 3))(rows:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used"=>actualOldComponentCoordinates432 w Sraw Zreads


theorem actualOldLaterProvenanceConditionalCharge432
    (odd:Mark→Bool)(q:Mark→ZMod 4)(h y:ℝ)(β:ℂ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(Weight:(Used→ℝ)→ℂ)(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(out:Finset Out)
    (hPrior:∀z j A C d bs,∀F∈roles.map
      (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs (chart z))),
      actualOldMarkedBankGrade432 q actualOldSignedCharge432 F)
    (hComp:∀j,((Lw.raw j).map actualOldSignedCharge432).sum=0)
    (hPost:∀z,actualOldExteriorCharge432 actualOldSignedCharge432 0 (V(chart z)))
    (hPlus:∀z i j,actualOldNativeChiralSide432 i=false→
      ∀p:(W (chart z)).Pplus.bank.Path i j,(W (chart z)).Pplus.bank.coef i j p=0)
    (hMinus:∀z i j,actualOldNativeChiralSide432 i=true→
      ∀p:(W (chart z)).Pminus.bank.Path i j,(W (chart z)).Pminus.bank.coef i j p=0)
    (hn:actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed w rows Sraw Zreads odd h y β divisor V chart Weight I cs out≠0):
    ∑i∈out,actualOldSignedCharge432 i=∑i∈I,q i:=by
  by_contra hp
  apply hn
  have hzero:∀z:Used→ℝ,actualOldLaterSelectedProvenanceDirectRead432 D SLog mult roles W0 W
      agree ho hc Lw allowed T pAllowed odd h divisor V I cs out (chart z)=0:=by
    intro z
    by_contra he
    exact hp (actualOldLaterSelectedProvenanceCharge432 D SLog mult roles W0 W agree ho hc
      Lw allowed T pAllowed odd q h divisor V I cs out (chart z)
      (hPrior z) hComp (hPost z) (hPlus z) (hMinus z) he)
  unfold actualOldLaterProvenanceConditional432 actualOldNextUsedBasisIntegral432
  simp_rw [hzero,zero_mul]
  simp

end
end Step17Source.Occupied.Marked
