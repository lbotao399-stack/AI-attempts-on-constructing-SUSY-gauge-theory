import ActualOldLaterNextPrimitiveMeasurable432
import ActualOldLaterNextConditionalBank432
import ActualPreviousUsedCoefficientJointMeasurable432
import ActualSelectedWindowPrimitiveMeasurable432

/-! Direct actual chronological next conditional bank is Borel
in the earlier held parameter. Fixed original selected window/
used roster. Measurable true selected row columns, previous
carried entries and current primitive numerical reads suffice.
Separate exact original integrated price supplies quantitative
integrability/bounds. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{E S K Mark Chart I RR:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
variable [Fintype I][DecidableEq I][Fintype RR]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (T:Chart→ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (w:Windows I (Link N.val×Fin 3))
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used" => actualOldComponentCoordinates432 w Sraw Zreads


variable {Z:Type}[MeasurableSpace Z]
variable (A:Z→Rows (Link N.val×Fin 3) RR)

theorem actualOldLaterNextConditionalBank_measurable432
    (odd:Mark→Bool)(h y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (hCov:∀v,(w.cov (A v)).PosDef)
    (hRows:∀r x,Measurable (fun v=>(A v).L r x))
    (divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (chart:Z×(Used→ℝ)→Chart)(weight:Z×(Used→ℝ)→ℂ)
    (hWeight:Measurable weight)
    (J:Finset Mark)(out:Finset Out)
    (hPrior:∀k∈O.keys,∀J' B,Measurable (fun p:Z×(Used→ℝ)=>
      actualOutputCoefficient B ((T (chart p)).entry D R P k J')))
    (hWord:∀j,Measurable (fun p:Z×(Used→ℝ)=>(Lw.word j (chart p)).term.1))
    (hDiv:Measurable (divisor∘chart))
    (hG:∀ B:Finset Out,Measurable (fun p:Z×(Used→ℝ)=>actualOutputCoefficient B (G (chart p))))
    (hOpen:∀i j q,Measurable (fun p:Z×(Used→ℝ)=>
      (actualOldResolvedOpen432 N M (W (chart p))).bank.coef i j
        ((ho (chart p)).shape i j q)))
    (hPair:∀i j q,Measurable (fun p:Z×(Used→ℝ)=>
      (actualOldResolvedPair432 N M (W (chart p))).bank.coef i j
        ((hc (chart p)).shape i j q))):
    Measurable (fun v:Z=>actualOldLaterNextConditionalBank432 D R P O T W0 W agree ho hc Lw
      w (A v) Sraw Zreads odd h y β divisor G (fun z=>chart (v,z))
      (fun z=>weight (v,z)) J out):=by
  let Q:=fun v=>actualHeldLocalPrecision w (A v) Used y
  have hQ:∀v,(Q v).PosDef:=by
    intro v
    exact (actualHeldLocalPrecision_supply w (A v) Used y hy (hCov v)).2.1
  have hM:∀i j,Measurable (fun v=>Q v i j):=by
    intro i j
    exact actualHeldUsedPrecision_measurable432 w A hRows Used y i j
  let F:=fun p:Z×(Used→ℝ)=>actualOldLaterNextOutputBasisRead432 D R P O T W0 W agree ho hc Lw
      odd h divisor G J out (chart p)
  have hF:Measurable F:=actualOldLaterNextOutputBasisRead_fromPrimitiveMeasurable432
      D R P O T W0 W agree ho hc Lw odd h divisor G J out chart
      hPrior hWord hDiv hG hOpen hPair
  exact actualPreviousUsedCoefficient_measurable432 Q hQ hM β hβ F weight hF hWeight

end
end Step17Source.Occupied.Marked
