import ActualOldNativeFirstSignedRawMIDRead432
import ActualOldNativeRawSharedSiteGeometry432
/-! FIRST raw Q on the same original shared protected physical site
table and step.L/J tag geometry. The live MID field is the literal
two-hard-link raw product, not the copied chosen frame. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable (N M:ℕ+)(step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)
variable (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local notation "Geometry" => (actualOldNativeRawSharedSiteGeometry432 (step:=step) (hNM:=hNM) T
  axialDecode member decode δF δQ Cn)
def actualFirstNativeRawTaggedNoise432(U:Paper.GaugeField (N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1):Config M.val:=
  rawPredictor432 Geometry (actualFirstRawMIDConfig432 N cutN U) a b hδ
theorem actualFirstNativeRawTaggedNoiseReadEq432(U V:Paper.GaugeField (N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(e:Link M.val)
    (hr:∀q∈actualFirstRawMIDPredictorReads432 N M cutF cutN Geometry e,
      sourceConfig (N*2) cutF U q=sourceConfig (N*2) cutF V q):
    actualFirstNativeRawTaggedNoise432 N M step hNM cutN T axialDecode member decode δF δQ Cn U a b hδ e=
    actualFirstNativeRawTaggedNoise432 N M step hNM cutN T axialDecode member decode δF δQ Cn V a b hδ e:=by
  exact actualFirstRawMIDPredictorReadEq432 N M cutF cutN Geometry U V a b hδ e hr
theorem actualFirstNativeSignedRawTaggedNoiseReadEq432(h:ActualFirstSignedChannel432)
    (U V:Paper.GaugeField (N*2))(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:δQ≤1)(e:Link M.val)
    (hr:∀q∈actualFirstSignedRawMIDPredictorReads432 N cutF h M cutN Geometry e,
      sourceConfig (N*2) cutF U q=sourceConfig (N*2) cutF V q):
    actualOldNativeSignedPhysicalField432 h
      (actualFirstNativeRawTaggedNoise432 N M step hNM cutN T axialDecode member decode δF δQ Cn U a b hδ) e=
    actualOldNativeSignedPhysicalField432 h
      (actualFirstNativeRawTaggedNoise432 N M step hNM cutN T axialDecode member decode δF δQ Cn V a b hδ) e:=by
  exact actualFirstSignedRawMIDPredictorReadEq432 N cutF h M cutN Geometry U V a b hδ e hr
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRawTaggedNoiseReadEq432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeSignedRawTaggedNoiseReadEq432
