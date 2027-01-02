import ActualOldNativeAffineSignedT0Connector432
import OriginalActualRepairPathCompatibility851
import OriginalActualPredictorTrueMean851

/-! Exact projected objective under signed T0 box-draw reindex. Every
ordered draw has its original uniform weight; the decoder repetitions
are not discarded. Inversion of both connector and candidate preserves
the literal SU2 relative chord. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualFrameCompletedProjector851
noncomputable section
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldNativeRawPushObjective432{D B:Type}[Fintype D][Fintype B]
    (decode:D→B)(X:B→SU2)(q:SU2):
    actualObjective X (actualOldBoxPushWeight432 decode) q=
      ∑d:D,actualOldUniformReference432 D d*chord (q*(X (decode d))⁻¹)^2:=by
  classical
  unfold actualObjective actualOldBoxPushWeight432
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp [ite_mul,eq_comm]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "I" => ActualOldNativeT0Label432 step.L step.J
local notation "AA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
variable (h:ActualOldNativeAffineChannel432)
local notation "E" => actualOldNativeAffineSignedT0Label432 step.L step.J h
local notation "dec" => actualOldNativeT0BondDecode432 step.L step.J

def actualOldNativeSignedBondCandidate432(h:ActualOldNativeAffineChannel432)(i:Fin 4)(q:SU2):SU2:=
  if h.2 i then q else q⁻¹
theorem actualOldNativeSignedBondCandidateInv432(i:Fin 4):
    Function.Involutive (actualOldNativeSignedBondCandidate432 h i):=by
  intro q
  cases hi:h.2 i <;> simp [actualOldNativeSignedBondCandidate432,hi]

theorem actualOldNativeAffineSignedT0BondCost432(U:Config N.val)
    (a a':Site M.val→AA)(y:Site M.val)(i:Fin 4)(hOdd:step.L%2=1)
    (hFrame:∀z∈({y,advance y i}:Finset (Site M.val)),∀u:I,
      rawSelectedFrame432 G (actualOldNativeAffineSignedField432 U h) a' z u=
        rawSelectedFrame432 G U a (actualOldNativeAffineSignedSite432 h z) (E u))
    (q:SU2):
    actualObjective (rawConnector432 G (actualOldNativeAffineSignedField432 U h) a' (y,i))
      (rawBondWeight432 G (y,i)) (actualOldNativeSignedBondCandidate432 h i q)=
    actualObjective (rawConnector432 G U a (actualOldNativeAffineSignedStored432 h (y,i)))
      (rawBondWeight432 G (actualOldNativeAffineSignedStored432 h (y,i))) q:=by
  change actualObjective _ (actualOldBoxPushWeight432 dec) _=
    actualObjective _ (actualOldBoxPushWeight432 dec) _
  rw [actualOldNativeRawPushObjective432,actualOldNativeRawPushObjective432]
  conv_rhs => rw [←Equiv.sum_comp (actualOldNativeAffineSignedT0Draw432 step.L step.J h)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [actualOldNativeAffineSignedT0Connector432 _ _ _ _ h U a a' y i d hOdd hFrame]
  unfold actualOldUniformReference432 actualOldNativeSignedBondCandidate432
  cases hi:h.2 i
  · simp only [hi,Bool.false_eq_true,if_false,relativeChordInv]
  · simp only [hi,if_true]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPushObjective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0BondCost432
