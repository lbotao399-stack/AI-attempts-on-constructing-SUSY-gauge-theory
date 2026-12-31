import ActualOldLaterSelectedProvenanceDirectRead432
import ActualOldInheritedProvenanceMeasurable432
import ActualOldLaterTransportedWickCoefficientMeasurable432
import ActualOldInheritedChosenBasisReadMeasurable432

/-! Exact actual selected provenance Borel on fixed complete
physical structural roster. All actual role guards and rare
coefficients supplied per bs,d, before signed finite sums. -/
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
variable {Z:Type}[MeasurableSpace Z]
variable (chart:Z→Chart)(odd:Mark→Bool)(h:ℝ)
variable (divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
variable (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)
variable (hPrior:∀j A C d bs,∀k∈roles,∀J B,
  Measurable (fun z:Z=>actualOutputCoefficient B
    (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs (chart z)) k J)))
variable (hWord:∀j,Measurable (fun z:Z=>(Lw.word j (chart z)).term.1))
variable (hDiv:Measurable (divisor∘chart))
variable (hG:∀B:Finset Out,Measurable (fun z:Z=>actualOutputCoefficient B (V (chart z))))
variable (hOpen:∀i j p,Measurable (fun z:Z=>
  (actualOldResolvedOpen432 N M (W (chart z))).bank.coef i j ((ho (chart z)).shape i j p)))
variable (hPair:∀i j p,Measurable (fun z:Z=>
  (actualOldResolvedPair432 N M (W (chart z))).bank.coef i j ((hc (chart z)).shape i j p)))


include hPrior hWord hDiv hG hOpen hPair in
theorem actualOldLaterProvenanceAssignedRead_measurable432
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (bs:List (Basis×Basis)):
    Measurable (fun z:Z=>actualOldLaterProvenanceAssignedRead432 D SLog mult roles W0 W agree ho hc Lw
      T odd h divisor V I cs out j A C d bs (chart z)):=by
  classical
  let ws:=roles.map (fun k (z:Z)=>actualOldLaterPhysicalRoleEntry432 D SLog mult
    (T j A C d bs (chart z)) k)
  have hws:∀F∈ws,∀J B,Measurable (fun z:Z=>actualOutputCoefficient B (F z J)):=by
    intro F hF J B
    obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hF
    exact hPrior j A C d bs k hk J B
  have hA:Measurable (fun z:Z=>actualOldInheritedChosenProvenance432 odd
      (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs (chart z)))) I cs A bs):=by
    simpa only [ws,List.map_map,Function.comp_apply] using
      actualOldInheritedChosenProvenanceMeasurable432 odd ws hws I cs A bs
  have hC:Measurable (fun z:Z=>actualOutputCoefficient C
      ((Lw.word j (chart z)).term.1 • actualComparisonCanonicalSymbol (Lw.word j (chart z)).term.2)):=by
    simp only [map_smul,smul_eq_mul,Lw.rawEq]
    exact (hWord j).mul measurable_const
  have hW:∀B:Finset Out,Measurable (fun z:Z=>actualOutputCoefficient B
      (actualPathAssignmentVector (actualOldLaterInheritedThreeListKey432 A C)
        (actualOldResolvedOpen432 N M (W (chart z))).bank
        (actualOldResolvedPair432 N M (W (chart z))).bank h
        (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
          (ho (chart z)) (hc (chart z)) d))):=
    fun B=>actualOldLaterTransportedWickCoefficient_measurable432 W0 W agree ho hc
      h chart A C d B hOpen hPair
  simp only [actualOldLaterProvenanceAssignedRead432,actualOldLaterProvenanceAssignedScalar432,
    map_smul,smul_eq_mul,actualExteriorProductCoefficient]
  apply Measurable.mul
  · exact (((measurable_const.mul hA).mul hC).mul hDiv)
  · apply Finset.measurable_sum _
    intro B _
    apply Finset.measurable_sum _
    intro Q _
    exact ((hG B).mul (hW Q)).mul measurable_const

include hPrior hWord hDiv hG hOpen hPair in
theorem actualOldLaterSelectedProvenanceDirectRead_measurable432:
    Measurable (fun z:Z=>actualOldLaterSelectedProvenanceDirectRead432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed odd h divisor V I cs out (chart z)):=by
  classical
  unfold actualOldLaterSelectedProvenanceDirectRead432
  apply Finset.measurable_sum _;intro j _
  apply Finset.measurable_sum _;intro A _
  apply Finset.measurable_sum _;intro C _
  apply Finset.measurable_sum _;intro d _
  induction (actualOldInheritedProvenanceRoster432 (N:=N) roles.length) with
  | nil=>simp;exact measurable_const
  | cons bs rest ih=>
    simp only [List.map_cons,List.sum_cons]
    apply Measurable.add _ ih
    by_cases hAllow:allowed I cs j A C d && pAllowed I cs j A C d bs
    · simpa [hAllow] using actualOldLaterProvenanceAssignedRead_measurable432
        D SLog mult roles W0 W agree ho hc Lw T chart odd h divisor V I cs out
        hPrior hWord hDiv hG hOpen hPair j A C d bs
    · simp [hAllow];exact measurable_const

end
end Step17Source.Occupied.Marked
