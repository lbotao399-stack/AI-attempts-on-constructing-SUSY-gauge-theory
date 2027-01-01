import ActualOldLaterSelectedGroupPrice432
import ActualOldSelectedMaskedEmittedBasis432

/-! Direct actual selected MASKED previous conditional read
to the emitted raw exterior-basis record. Exact selected mask
termwise h donor, not the earlier full global d-sum identity.
Use one original used-coordinate integral with the entire
scalar factor, and the common positive all-d majorant only
as bound. Actual connected emission, complete prior reads and
component guard/owner price are supplied by original source. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart I RR ReadNext:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
variable [Fintype I][DecidableEq I][Fintype RR]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles:List Role)(T:Chart→Prior)
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (w:Windows I (Link N.val×Fin 3))(A:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used" => actualOldComponentCoordinates432 w Sraw Zreads


variable {Site:Type}[DecidableEq Site]
variable (I0:Finset Mark)(cs0:List (Finset Mark×Finset Mark))
local notation "GroupMask" => actualOldLaterSelectedGroupMask432 W0 Lw allowed I0 cs0

/-- Actual one-group raw coefficient on the SAME chosen used
Gaussian. It is the selected physical read with group mask;
raw h=1 means remove exterior letter-weight only, after the
prior physical input bank already has its correct raw carry. -/
def actualOldLaterSelectedGroupRaw432
    (odd:Mark→Bool)(y:ℝ)(β:ℂ)(divisor:Chart→ℂ)
    (Vg:Chart→OldInheritedExt432 M.val)(chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (out:Finset Out):ℂ:=
  actualOldLaterSelectedPhysicalRoleConditionalBank432 D SLog mult roles T W0 W agree ho hc
    Lw GroupMask w A Sraw Zreads odd 1 y β divisor Vg chart weight I0 out

/-- Integrate this ONE group using precisely its OWN pre-sum
group price. Whole all-cs p_next must not be charged again for
each group. Same selected h-independent mask gives the exact
raw h^out carry. -/
theorem actualOldLaterSelectedGroupRaw_price432
    (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)
    (Vg:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (R0:ℝ)(out:Finset Out)
    (hPoint:∀z:Used→ℝ,
      ‖actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v))
        I0 cs0 out (chart z)‖≤
        actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
          h p divPrice gPrice wo wp I0 cs0 out)
    (hInt:Integrable (fun z:Used→ℝ=>
      actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v))
        I0 cs0 out (chart z)*weight z*actualComplexDensity (actualHeldLocalPrecision w A Used y) β z))
    (hScalarInt:Integrable (fun z:Used→ℝ=>‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖))
    (hR:(∫z:Used→ℝ,‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖)≤R0):
    ‖actualOldLaterSelectedGroupRaw432 D SLog mult roles T W0 W agree ho hc Lw allowed
      w A Sraw Zreads I0 cs0 odd y β divisor Vg chart weight out‖≤
      (actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
          h p divPrice gPrice wo wp I0 cs0 out*R0)/h^out.card:=by
  have hp:0≤actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
    h p divPrice gPrice wo wp I0 cs0 out:=(norm_nonneg _).trans (hPoint 0)
  have hv:=actualOldNextUsedBasisIntegral_bound432 w A Used y β weight
    (fun z=>actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
      allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v)) I0 cs0 out (chart z))
    (actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
      h p divPrice gPrice wo wp I0 cs0 out) R0 hp hPoint hInt hScalarInt hR
  exact actualOldLaterSelectedPhysicalRoleRawConditionalPrice432 D SLog mult roles T W0 W agree ho hc
    Lw GroupMask w A Sraw Zreads odd h y hh β divisor Vg chart weight I0 out _ hv

/-- Exact actual connected-stage activity is constructed from
one genuine valid original chain of the real source. It has
the true nonempty markedInput list (not I.card), actual
physical X and actual flag support, and raw selected value. -/
def actualOldLaterSelectedGroupConnectedActivity432
    (X Dflag:Finset Site)(valid:actualOldValidSubsetChain432 I0 cs0)
    (odd:Mark→Bool)(y:ℝ)(β:ℂ)(divisor:Chart→ℂ)
    (Vg:Chart→OldInheritedExt432 M.val)(chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ):
    ActualIntegratedFullActivity (Site:=Site)(ExtLabel:=Mark)(Out:=Out):=
  actualOldSelectedIntegratedActivity432 X Dflag I0 cs0 valid
    (actualOldEmittedExterior432
      (fun J out=>if J=I0 then
        actualOldLaterSelectedGroupRaw432 D SLog mult roles T W0 W agree ho hc Lw allowed
          w A Sraw Zreads I0 cs0 odd y β divisor Vg chart weight out else 0) I0)

theorem actualOldLaterSelectedGroupConnectedActivity_read432
    (X Dflag:Finset Site)(valid:actualOldValidSubsetChain432 I0 cs0)
    (odd:Mark→Bool)(y:ℝ)(β:ℂ)(divisor:Chart→ℂ)
    (Vg:Chart→OldInheritedExt432 M.val)(chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (out:Finset Out):
    actualOutputCoefficient out
      (actualOldLaterSelectedGroupConnectedActivity432 D SLog mult roles T W0 W agree ho hc
        Lw allowed w A Sraw Zreads I0 cs0 X Dflag valid odd y β divisor Vg chart weight).value=
    actualOldLaterSelectedGroupRaw432 D SLog mult roles T W0 W agree ho hc Lw allowed
      w A Sraw Zreads I0 cs0 odd y β divisor Vg chart weight out:=by
  unfold actualOldLaterSelectedGroupConnectedActivity432 actualOldSelectedIntegratedActivity432
  rw [actualOldEmittedExterior_coeff432]
  simp

end
end Step17Source.Occupied.Marked
