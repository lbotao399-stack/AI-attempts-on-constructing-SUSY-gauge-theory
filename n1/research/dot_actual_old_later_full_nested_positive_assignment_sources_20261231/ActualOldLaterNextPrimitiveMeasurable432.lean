import ActualOldInheritedChosenBasisReadMeasurable432
import ActualOldLaterTransportedWickCoefficientMeasurable432

/-! Whole next Borel closure from genuine measurable local
numeric producers: prior numbered basis reads, one coefficient
per complete fixed Duhamel word, transported actual O/C labels,
post graph and divisor. All original structural choices stay
finite and fixed. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
open MeasureTheory
noncomputable section
variable {N M:ℕ+}{E S K Mark Chart:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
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


variable {Z:Type}[MeasurableSpace Z]



theorem actualOldLaterNextOutputBasisRead_fromPrimitiveMeasurable432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(out:Finset Out)(chart:Z→Chart)
    (hPrior:∀k∈O.keys,∀J A,
      Measurable (fun v:Z=>actualOutputCoefficient A ((T (chart v)).entry D R P k J)))
    (hWord:∀j,Measurable (fun v:Z=>(Lw.word j (chart v)).term.1))
    (hDiv:Measurable (divisor∘chart))
    (hG:∀ B:Finset Out,Measurable (fun v:Z=>actualOutputCoefficient B (G (chart v))))
    (hOpen:∀i j p,Measurable (fun v:Z=>
      (actualOldResolvedOpen432 N M (W (chart v))).bank.coef i j
        ((ho (chart v)).shape i j p)))
    (hPair:∀i j p,Measurable (fun v:Z=>
      (actualOldResolvedPair432 N M (W (chart v))).bank.coef i j
        ((hc (chart v)).shape i j p))):
    Measurable (fun v:Z=>actualOldLaterNextOutputBasisRead432 D R P O T W0 W agree ho hc Lw
        odd h divisor G I out (chart v)):=by
  classical
  apply actualOldLaterNextOutputBasisRead_measurable432 D R P O T W0 W agree ho hc Lw
  intro cs j A C d
  apply actualOldLaterInheritedAssignedCoefficient_measurable432
      D R P O T W0 W agree ho hc Lw odd h divisor G I out chart cs j A C d
  · let ws:=O.keys.map (fun k (v:Z)=>(T (chart v)).entry D R P k)
    have hws:∀F∈ws,∀J B,Measurable (fun v:Z=>actualOutputCoefficient B (F v J)):=by
      intro F hF J B
      obtain ⟨k,hk,rfl⟩:=List.mem_map.mp hF
      exact hPrior k hk J B
    simpa only [ws,List.map_map,Function.comp_apply] using
      (actualOldInheritedChosenBasisRead_measurable432 odd ws hws I cs A)
  · simp only [map_smul,smul_eq_mul,Lw.rawEq]
    exact (hWord j).mul measurable_const
  · exact hDiv
  · exact hG
  · intro B
    exact actualOldLaterTransportedWickCoefficient_measurable432 W0 W agree ho hc
      h chart A C d B hOpen hPair

end
end Step17Source.Occupied.Marked
