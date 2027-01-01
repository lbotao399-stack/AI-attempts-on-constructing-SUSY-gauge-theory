import ActualOldLaterInheritedAssignedCoefficientMeasurable432
import ActualGeneratedPayloadMeasurable432

/-! Physically transported O/C assignment on a common selected
chart: fixed label roster, numerical coefficients taken from
the actual current bank via the exact read-shape equivalences.
No measurable dependent type or numerical zero-based relabel. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickGeneratedBase851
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



theorem actualOldLaterTransportedWickCoefficient_measurable432
    (h:ℝ)(chart:Z→Chart)(A C:Basis)
    (d:ActualOldLaterInheritedWickAssignment432 W0 A C)(out:Finset Out)
    (hOpen:∀i j p,Measurable (fun v:Z=>
      (actualOldResolvedOpen432 N M (W (chart v))).bank.coef i j
        ((ho (chart v)).shape i j p)))
    (hPair:∀i j p,Measurable (fun v:Z=>
      (actualOldResolvedPair432 N M (W (chart v))).bank.coef i j
        ((hc (chart v)).shape i j p))):
    Measurable (fun v:Z=>actualOutputCoefficient out
      (actualPathAssignmentVector (actualOldLaterInheritedThreeListKey432 A C)
        (actualOldResolvedOpen432 N M (W (chart v))).bank
        (actualOldResolvedPair432 N M (W (chart v))).bank h
        (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
          (ho (chart v)) (hc (chart v)) d))):=by
  classical
  let key:=actualOldLaterInheritedThreeListKey432 A C
  rw [show (fun v:Z=>actualOutputCoefficient out
      (actualPathAssignmentVector key
        (actualOldResolvedOpen432 N M (W (chart v))).bank
        (actualOldResolvedPair432 N M (W (chart v))).bank h
        (actualPhysicalAssignmentTransport432 key
          (ho (chart v)) (hc (chart v)) d)))=
      (fun v:Z=>generatedActualPayload
        (actualPhysicalOpenPullCoeff432 key (ho (chart v)))
        (actualPhysicalPairPullCoeff432 key (hc (chart v))) (fun _ p=>p.1) h out d) from by
    funext v
    rw [←actualOldPulledVector_eq_transported432 key (ho (chart v)) (hc (chart v)) d h]
    exact actualChartGeneratedVector_coeff432 _ _ _ _ _ _ _]
  exact actualGeneratedPayload_measurable432
    (fun v=>actualPhysicalOpenPullCoeff432 key (ho (chart v)))
    (fun v=>actualPhysicalPairPullCoeff432 key (hc (chart v)))
    (fun _ p=>p.1) h
    (fun i p=>hOpen (key i) p.1 p.2)
    (fun i j p=>hPair (key i) (key j) p) d out

end
end Step17Source.Occupied.Marked
