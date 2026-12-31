import ActualOldLaterSelectedPhysicalRoleConditionalRawPrice432
import ActualOldEmittedPriorRoleBank432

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

structure ActualOldEmittedBasisRecord432 (M:ℕ+)(Mark ReadNext:Type) where
  raw:Finset Mark→Finset (SignedSlot (Slot M.val))→ℂ
  price:Finset Mark→Finset (SignedSlot (Slot M.val))→ℝ
  priceBound:∀J out,‖raw J out‖≤price J out
  reads:Finset Mark→List ReadNext

/-- One actual selected masked component output coefficient
record, with literal input fields and same one used integral.
Its output labels are physical old coarse slots. Reads is the
original carried complete source record in the next history
read type, NOT obtained from a nonzero test on raw. -/
def actualOldSelectedMaskedEmittedBasis432
    (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)
    (Vg:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (R0:ℝ)(reads:Finset Mark→List ReadNext)
    (hPoint:∀J out (z:Used→ℝ),
      ‖actualOldLaterSelectedPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v)) J out (chart z)‖≤
      actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw h p divPrice gPrice wo wp J out)
    (hInt:∀J out,Integrable (fun z:Used→ℝ=>
      actualOldLaterSelectedPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v)) J out (chart z)*weight z*
      actualComplexDensity (actualHeldLocalPrecision w A Used y) β z))
    (hScalarInt:Integrable (fun z:Used→ℝ=>‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖))
    (hR:(∫z:Used→ℝ,‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖)≤R0):
    ActualOldEmittedBasisRecord432 M Mark ReadNext where
  raw J out:=actualOldLaterSelectedPhysicalRoleConditionalBank432 D SLog mult roles T W0 W agree ho hc
    Lw allowed w A Sraw Zreads odd 1 y β divisor Vg chart weight J out
  price J out:=(actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw
    h p divPrice gPrice wo wp J out*R0)/h^out.card
  priceBound J out:=by
    have hp:0≤actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw
      h p divPrice gPrice wo wp J out:=(norm_nonneg _).trans (hPoint J out 0)
    have hv:=actualOldLaterSelectedPhysicalRoleConditionalBank_bound432 D SLog mult roles T W0 W
      agree ho hc Lw allowed w A Sraw Zreads odd h y β divisor
      (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v)) chart weight p divPrice gPrice wo wp
      J out R0 hp (hPoint J out) (hInt J out) hScalarInt hR
    exact actualOldLaterSelectedPhysicalRoleRawConditionalPrice432 D SLog mult roles T W0 W agree ho hc
      Lw allowed w A Sraw Zreads odd h y hh β divisor Vg chart weight J out _ hv
  reads:=reads

/-- Assemble the next actual additive emission roster out of
its complete selected source coefficients. Every component
record already includes its exact signed connected coefficient
and original divisor; no inference that a final K factors into
initial owners. The supplied original emit map is authoritative. -/
def actualOldSelectedMaskedEmittedRoleSource432 {Q Eout Kout:Type}
    (keys:List Q)(hn:keys.Nodup)(emit:Q→Eout⊕Kout)
    (B:Q→ActualOldEmittedBasisRecord432 M Mark ReadNext):
    ActualOldEmittedPhysicalRoleSource432 (N:=M)
      (Q:=Q)(E:=Eout)(K:=Kout)(Mark:=Mark)(Read:=ReadNext) where
  keys:=keys
  nodup:=hn
  emission:=emit
  raw q:=(B q).raw
  price q:=(B q).price
  priceBound q _ :=(B q).priceBound
  reads q:=(B q).reads

end
end Step17Source.Occupied.Marked
