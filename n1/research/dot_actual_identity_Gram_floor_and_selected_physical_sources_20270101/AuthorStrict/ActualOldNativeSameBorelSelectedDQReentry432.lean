import ActualOldNativeRawDQSameLawEndpoints432
import ActualOldPhysicalBorelFrameBank432
import ActualOldNativeChosenLogBasedMin432
import ActualOldPhysicalReferenceGermDerivativeRebind432
import ActualOldNativeRawPhysicalPathEq432


/-! Actual historical raw predictor and direct physical DQ have
the same derivative on their genuine selected smooth success
branch. The actual inserted field, global chosen h/c compact
minima, uniform before-L threshold, original decoder table and
both successful masks are retained. No arbitrary DQ callback,
external H inverse, or continuity of minimizer selection. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 2000000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(q:ActualOldDirectCol432 N)
local notation "b" => actualOldDirectFrameInput432 N q
local notation "Ut" => fun t:ℝ=>actualOldPhysicalInsertedField432 U (t • b)
local notation "Wt" => fun y:Site M.val=>actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)

/-- The same original Borel-selected h/c bank is evaluated at the
literal inserted field, not re-selected on a new semantic law. -/
def actualOldNativeSameBorelFrameBank432(y:Site M.val):=
  actualOldPhysicalBorelFrameBank432 (fineCenter step.L step.hL hNM y) T.lift (T.order y)

local notation "B" => actualOldNativeSameBorelFrameBank432 (hNM:=hNM) T

def actualOldNativeSameBorelFrameRead432(U0:Config N.val)(y:Site M.val):FrameVec I:=
  fun p=>actualOldCompactLogVector432 ((B y).c ((B y).h U0)*(B y).h U0 p.1) p.2

def actualOldNativeSameBorelSharedTable432(U0:Config N.val):ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I):=
  {T with z:=actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T U0}

local notation "Tsel" => actualOldNativeSameBorelSharedTable432 (hNM:=hNM) T U

def actualOldNativeSameBorelHCurve432(t:ℝ)(y:Site M.val):I→SU2:=(B y).h ((Ut) t)
def actualOldNativeSameBorelCCurve432(t:ℝ)(y:Site M.val):SU2:=(B y).c ((B y).h ((Ut) t))
local notation "H" => actualOldNativeSameBorelHCurve432 (hNM:=hNM) T U q
local notation "C" => actualOldNativeSameBorelCCurve432 (hNM:=hNM) T U q
local notation "Z" => actualOldNativeChosenLogFamily432 H C

theorem actualOldNativeSameBorelFrameLogReentry432(t:ℝ)(y:Site M.val):
    (Z) t y=actualOldNativeSameBorelFrameRead432 (hNM:=hNM) T ((Ut) t) y:=rfl

theorem actualOldNativeSameBorelChosenBondReentry432(e:Link M.val):
    actualOldNativeRawPhysicalPathBond432 (hNM:=hNM) T Z 0 e=
      actualFirstSharedSiteBondRecord432 N M step.L step.J (Tsel) step.hL hNM e:=by
  have he:(Ut) 0=U:=by simp [actualOldPhysicalInsertedFieldZero432]
  unfold actualOldNativeRawPhysicalPathBond432 actualFirstSharedSiteBondRecord432
    actualOldNativeSameBorelSharedTable432
  simp only [actualOldNativeSameBorelFrameLogReentry432,he]

theorem actualOldNativeSameBorelSelectedDQReentry432
    (a:Site M.val→TagA)(β:Link M.val→TagB)(hδQ:δQ≤1)(e:Link M.val)
    (hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hL:rawSiteOK432 G U e.1)(hR:rawSiteOK432 G U (advance e.1 e.2))
    (hBond:rawBondOK432 G U a e)
    (hmember:∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=T.member d):
    let D:=actualFirstSharedSiteBondRecord432 N M step.L step.J (Tsel) step.hL hNM e
    fundamental (rawPredictor432 G U a β hδQ e)=actualOldDirectReferencePredictorMatrix432 N U D ∧
    HasDerivAt (fun t=>fundamental (rawPredictor432 G ((Ut) t) a β hδQ e))
      (deriv (actualOldDirectReferencePredictorGerm432 N U D q) 0) 0:=by
  have Hmin:∀(t:ℝ)(y:Site M.val),y=e.1∨y=advance e.1 e.2→∀(f:I→SU2),
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) ((H) t y)≤
      totalCost (actualOldOrderedCompactBasedPair432 ((Ut) t) ((Wt) y)) (fun _=>1/24) f:=by
    intro t y _ f
    exact (B y).hmin ((Ut) t) f
  have Cmin:∀(t:ℝ)(y:Site M.val),y=e.1∨y=advance e.1 e.2→∀(f:SU2),
      actualOldCompactMeanAngleCost432 ((H) t y) ((C) t y)≤actualOldCompactMeanAngleCost432 ((H) t y) f:=by
    intro t y _ f
    exact (B y).cmin ((H) t y) f
  have he:=actualOldNativeRawDQSameLawEndpoints432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    U q H C a β hδQ e hδ hsmall hL hR hBond hmember Hmin Cmin
  rw [actualOldNativeSameBorelChosenBondReentry432 (hNM:=hNM) T U q e] at he
  exact he
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelFrameLogReentry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelChosenBondReentry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameBorelSelectedDQReentry432
