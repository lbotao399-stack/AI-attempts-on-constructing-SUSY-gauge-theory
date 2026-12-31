import ActualOldLaterNextConditionalBank432

/-! Bounded actual complete chosen coefficient against the original
single scalar-weighted used density. No separate integrability
hypothesis per selected path or output basis; actual source
measurability remains required. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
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
variable (w:Windows I (Link N.val×Fin 3))(A:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used" => actualOldComponentCoordinates432 w Sraw Zreads


theorem actualOldLaterNextSelectedIntegrable432
    (odd:Mark→Bool)(h y:ℝ)(β:ℂ)(divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (J:Finset Mark)(out:Finset Out)
    (hPoint:∀z:Used→ℝ,
      ‖actualOldLaterNextOutputBasisRead432 D R P O T W0 W agree ho hc Lw
        odd h divisor G J out (chart z)‖≤
      actualOldLaterNextOutputBasisBank432 D R P O W0 Lw h p divPrice gPrice wo wp J out)
    (hMeas:AEStronglyMeasurable (fun z:Used→ℝ=>
      actualOldLaterNextOutputBasisRead432 D R P O T W0 W agree ho hc Lw
        odd h divisor G J out (chart z)))
    (hScalar:Integrable (fun z:Used→ℝ=>
      weight z * actualComplexDensity (actualHeldLocalPrecision w A Used y) β z)):
    Integrable (fun z:Used→ℝ=>
      actualOldLaterNextOutputBasisRead432 D R P O T W0 W agree ho hc Lw
        odd h divisor G J out (chart z)*weight z*
      actualComplexDensity (actualHeldLocalPrecision w A Used y) β z):=by
  let C := actualOldLaterNextOutputBasisBank432 D R P O W0 Lw h p divPrice gPrice wo wp J out
  let q := fun z:Used→ℝ=>weight z*actualComplexDensity (actualHeldLocalPrecision w A Used y) β z
  let F := fun z:Used→ℝ=>actualOldLaterNextOutputBasisRead432 D R P O T W0 W agree ho hc Lw
        odd h divisor G J out (chart z)
  have hq:Integrable q:=hScalar
  have hF:AEStronglyMeasurable F:=hMeas
  have hd:Integrable (fun z=>C*‖q z‖):=hq.norm.const_mul C
  have hI:Integrable (fun z=>F z*q z):=by
    apply hd.mono' (hF.mul hq.aestronglyMeasurable)
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hPoint z) (norm_nonneg _)
  simpa only [F,q,mul_assoc] using hI

end
end Step17Source.Occupied.Marked
