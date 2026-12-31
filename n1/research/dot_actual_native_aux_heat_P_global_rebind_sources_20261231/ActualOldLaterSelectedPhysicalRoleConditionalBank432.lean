import ActualOldLaterNextOutputBasisIntegratedEnvelope432
import ActualOldLaterSelectedPhysicalRoleOutputBasisBank432
import ActualOldLaterPhysicalRoleOutputBasisWeightedMass432

/-! Direct actual later next bank on one original reverse
selected component, not a generic coefficient substituted
for the source. The numerical source is exactly the actual
chosen subset/word/basis/Wick read, and the common next
basis majorant is its exact companion source bank. The
physical used scalar integral receipt is still required. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart I RR:Type}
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

/-- The actual chart from the genuine complete used reverse
coordinates and held record. The prior source and all local
read agreements are fixed by the actual chart family. -/
def actualOldLaterSelectedPhysicalRoleConditionalBank432
    (odd:Mark→Bool)(h y:ℝ)(β:ℂ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (J:Finset Mark)(out:Finset Out):ℂ:=
  actualOldNextUsedBasisIntegral432 w A Used y β weight
    (fun z=>actualOldLaterSelectedPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw allowed
      odd h divisor V J out (chart z))

/-- Direct actual next per-basis coefficient bound. The
previous exact common-basis source theorem supplies hPoint
from genuine prior/word/graph/path receipts; the integrated
same-law scalar receipt hR remains original, not inferred
from the Wick envelope. -/
theorem actualOldLaterSelectedPhysicalRoleConditionalBank_bound432
    (odd:Mark→Bool)(h y:ℝ)(β:ℂ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (J:Finset Mark)(out:Finset Out)(R0:ℝ)
    (hp:0≤actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw
      h p divPrice gPrice wo wp J out)
    (hPoint:∀z:Used→ℝ,
      ‖actualOldLaterSelectedPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw allowed
        odd h divisor V J out (chart z)‖≤
      actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw h p divPrice gPrice wo wp J out)
    (hInt:Integrable (fun z:Used→ℝ=>
      actualOldLaterSelectedPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw allowed
        odd h divisor V J out (chart z)*weight z*
      actualComplexDensity (actualHeldLocalPrecision w A Used y) β z))
    (hScalarInt:Integrable (fun z:Used→ℝ=>‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖))
    (hR:(∫z:Used→ℝ,‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖)≤R0):
    ‖actualOldLaterSelectedPhysicalRoleConditionalBank432 D SLog mult roles T W0 W agree ho hc Lw allowed w A Sraw Zreads
      odd h y β divisor V chart weight J out‖≤
      actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw h p divPrice gPrice wo wp J out*R0:=by
  exact actualOldNextUsedBasisIntegral_bound432 w A Used y β weight _
    _ R0 hp hPoint hInt hScalarInt hR

/-- The integrated common basis bank for all actual carried
mark subsets. The source price B is the genuine pre-sum
common NEXT output bank mass, never sup of a chart-wise L1
or a sum of separate physical marginals. -/
theorem actualOldLaterSelectedPhysicalRoleConditionalBankMass_bound432
    (odd:Mark→Bool)(r h y:ℝ)(hr:0≤r)(β:ℂ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (R0 B0:ℝ)(hR0:0≤R0)
    (hp:∀J out,0≤actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw
      h p divPrice gPrice wo wp J out)
    (hPoint:∀J out (z:Used→ℝ),
      ‖actualOldLaterSelectedPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw allowed
        odd h divisor V J out (chart z)‖≤
      actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw h p divPrice gPrice wo wp J out)
    (hInt:∀J out,Integrable (fun z:Used→ℝ=>
      actualOldLaterSelectedPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw allowed
        odd h divisor V J out (chart z)*weight z*
      actualComplexDensity (actualHeldLocalPrecision w A Used y) β z))
    (hScalarInt:Integrable (fun z:Used→ℝ=>‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖))
    (hR:(∫z:Used→ℝ,‖weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖)≤R0)
    (hMass:(∑J:Finset Mark,r^J.card*∑out:Finset Out,
      actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw
        h p divPrice gPrice wo wp J out)≤B0):
    (∑J:Finset Mark,r^J.card*∑out:Finset Out,
      ‖actualOldLaterSelectedPhysicalRoleConditionalBank432 D SLog mult roles T W0 W agree ho hc Lw allowed w A Sraw Zreads
        odd h y β divisor V chart weight J out‖)≤R0*B0:=by
  exact actualOldNextUsedBankMass_bound432 w A Used y β weight
    (fun J out z=>actualOldLaterSelectedPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw allowed
      odd h divisor V J out (chart z))
    (actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw h p divPrice gPrice wo wp)
    r R0 B0 hr hR0 hp hPoint hInt hScalarInt hR hMass


end
end Step17Source.Occupied.Marked
