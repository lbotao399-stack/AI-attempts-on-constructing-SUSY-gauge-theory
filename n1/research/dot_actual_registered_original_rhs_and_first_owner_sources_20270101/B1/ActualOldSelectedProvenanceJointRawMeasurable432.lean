import ActualOldLaterSelectedProvenanceDirectReadMeasurable432
import ActualOldLaterSelectedProvenanceConditionalRaw432
import ActualPreviousUsedCoefficientJointMeasurable432

/-! Actual selected one-cs provenance joint frozen parameter
Used integration; structural tables fixed, same physical law. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
open MeasureTheory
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
variable {P I RR:Type}[MeasurableSpace P][Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link N.val×Fin 3))(A:P→Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used"=>actualOldComponentCoordinates432 w Sraw Zreads
variable (chart:P×(Used→ℝ)→Chart)(odd:Mark→Bool)
variable (divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
variable (I0:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)
variable (Weight:P×(Used→ℝ)→ℂ)(y:ℝ)(β:ℂ)(hβ:0<β.re)
variable (hQ:∀p,(actualHeldLocalPrecision w (A p) Used y).PosDef)
variable (hQm:∀i j,Measurable (fun p=>actualHeldLocalPrecision w (A p) Used y i j))
variable (hWeight:Measurable Weight)

variable (hPrior:∀j A C d bs,∀k∈roles,∀J B,
  Measurable (fun z:P×(Used→ℝ)=>actualOutputCoefficient B
    (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs (chart z)) k J)))
variable (hWord:∀j,Measurable (fun z:P×(Used→ℝ)=>(Lw.word j (chart z)).term.1))
variable (hDiv:Measurable (divisor∘chart))
variable (hG:∀B:Finset Out,Measurable (fun z:P×(Used→ℝ)=>actualOutputCoefficient B (V (chart z))))
variable (hOpen:∀i j p,Measurable (fun z:P×(Used→ℝ)=>
  (actualOldResolvedOpen432 N M (W (chart z))).bank.coef i j ((ho (chart z)).shape i j p)))
variable (hPair:∀i j p,Measurable (fun z:P×(Used→ℝ)=>
  (actualOldResolvedPair432 N M (W (chart z))).bank.coef i j ((hc (chart z)).shape i j p)))


local notation "F"=>fun z:P×(Used→ℝ)=>actualOldLaterSelectedProvenanceDirectRead432
  D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed odd 1 divisor V I0 cs out (chart z)

theorem actualOldSelectedProvenanceJointRaw_eq432(p:P):
    actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed
      w (A p) Sraw Zreads odd 1 y β divisor V (fun z=>chart (p,z))
        (fun z=>Weight (p,z)) I0 cs out=
    ∫z:Used→ℝ,F (p,z)*Weight (p,z)*
      actualComplexDensity (actualHeldLocalPrecision w (A p) Used y) β z:=rfl

include hQ hQm hβ hWeight hPrior hWord hDiv hG hOpen hPair in
theorem actualOldSelectedProvenanceJointRawMeasurable432:
    Measurable (fun p:P=>actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed w (A p) Sraw Zreads odd 1 y β divisor V (fun z=>chart (p,z))
        (fun z=>Weight (p,z)) I0 cs out):=by
  have hF:Measurable F:=actualOldLaterSelectedProvenanceDirectRead_measurable432
    D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed chart odd 1 divisor V I0 cs out
    hPrior hWord hDiv hG hOpen hPair
  simp_rw [actualOldSelectedProvenanceJointRaw_eq432 D SLog mult roles W0 W agree ho hc Lw allowed
    T pAllowed w A Sraw Zreads chart odd divisor V I0 cs out Weight y β]
  exact actualPreviousUsedCoefficient_measurable432
    (fun p=>actualHeldLocalPrecision w (A p) Used y) hQ hQm β hβ F Weight hF hWeight

include hQ hQm hβ hWeight hPrior hWord hDiv hG hOpen hPair in
theorem actualOldSelectedProvenanceJointRawOuterIntegrable432
    (μ:Measure P)[IsFiniteMeasure μ]
    (cap:ℝ)(hcap:0≤cap)
    (hPrice:∀p:P,‖actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw allowed
      T pAllowed w (A p) Sraw Zreads odd 1 y β divisor V (fun z=>chart (p,z))
        (fun z=>Weight (p,z)) I0 cs out‖≤cap):
    Integrable (fun p:P=>actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw allowed
      T pAllowed w (A p) Sraw Zreads odd 1 y β divisor V (fun z=>chart (p,z))
        (fun z=>Weight (p,z)) I0 cs out) μ:=by
  have hm:=actualOldSelectedProvenanceJointRawMeasurable432 D SLog mult roles W0 W agree ho hc Lw allowed
    T pAllowed w A Sraw Zreads chart odd divisor V I0 cs out Weight y β hβ hQ hQm
    hWeight hPrior hWord hDiv hG hOpen hPair
  have hInt:Integrable (fun _ :P=>cap) μ:=integrable_const _
  exact hInt.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hPrice)

end
end Step17Source.Occupied.Marked
