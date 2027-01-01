import ActualOldLaterSelectedGroupConditionalActivity432
import ActualOldSelectedMaskedEmittedBasis432

/-! Exact per-cs emitted basis record: the true nonempty marked
input occurrence partition is retained before Connected(2),(3).
Use precisely ONE chosen structural group price; do not repeat
the full all-cs common output price for each group. The original
two connected/restore sums must still form the actual additive
emission records before grouping them into final E/K. -/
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

variable (I0:Finset Mark)(cs0:List (Finset Mark×Finset Mark))
variable (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)
variable (Vg:Chart→OldInheritedExt432 M.val)(chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
variable (p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
variable (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
variable (R0:ℝ)(reads:Finset Mark→List ReadNext)
local notation "Raw" =>
  actualOldLaterSelectedGroupRaw432 D SLog mult roles T W0 W agree ho hc Lw allowed
    w A Sraw Zreads I0 cs0 odd y β divisor Vg chart weight
local notation "GroupPrice" =>
  actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
    h p divPrice gPrice wo wp I0 cs0

/-- One genuine original group record, raw exterior basis exists
only at its declared external I0. Its exact one-cs pre-sum
majorant is used after the common single Used scalar integral.
The complete input occurrence list cs is retained by the
actual connected-stage activity client. -/
def actualOldSelectedGroupEmittedBasis432
    (hPoint:∀out (z:Used→ℝ),
      ‖actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v))
        I0 cs0 out (chart z)‖≤GroupPrice out)
    (hInt:∀out,Integrable (fun z:Used→ℝ=>
      actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v))
        I0 cs0 out (chart z)*weight z*actualComplexDensity (actualHeldLocalPrecision w A Used y) β z))
    (hScalarInt:Integrable (fun z:Used→ℝ=>‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖))
    (hR:(∫z:Used→ℝ,‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖)≤R0):
    ActualOldEmittedBasisRecord432 M Mark ReadNext where
  raw J out:=if J=I0 then Raw out else 0
  price J out:=if J=I0 then GroupPrice out*R0/h^out.card else 0
  priceBound J out:=by
    by_cases hJ:J=I0
    · simp only [hJ,if_true]
      exact actualOldLaterSelectedGroupRaw_price432 D SLog mult roles T W0 W agree ho hc Lw allowed
        w A Sraw Zreads I0 cs0 odd h y hh β divisor Vg chart weight p divPrice gPrice wo wp
        R0 out (hPoint out) (hInt out) hScalarInt hR
    · simp [hJ]
  reads:=reads

end
end Step17Source.Occupied.Marked
