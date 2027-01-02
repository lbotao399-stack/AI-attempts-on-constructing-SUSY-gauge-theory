import ActualOldNativeAffineSignedT0UniformPredictor432
import ActualOldNativeRawQLocalUniformThreshold432
/-! Original local gauge-transformed same signed Q is exactly the raw
reevaluation in the signed parent gauge on a successful spatial chart.
This is the hQLocal input of the original local contour mismatch, not
a presupposed global signed field equality. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
noncomputable section
set_option maxHeartbeats 1800000
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "AA" => ActualOldNativeT0AxialTag432 step.L step.J
local notation "BB" => ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty BB:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (order:Site M.val→FrameOrder)(δF δQ Cn:ℝ)
local notation "G" => actualOldNativeLiteralT0RawGeometry432 (hNM:=hNM) order 0 δF δQ Cn
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order 0
variable (h:ActualOldNativeAffineChannel432)
theorem actualOldNativeAffineSignedT0LocalQLaw432(U:Config N.val)
    (a a':Site M.val→AA)(b b':Link M.val→BB)(hδQ:δQ≤1)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (y:Site M.val)(i:Fin 4)(hOdd:step.L%2=1)
    (hSite:∀z∈({y,advance y i}:Finset (Site M.val)),
      rawSiteOK432 G U (actualOldNativeAffineSignedSite432 h z))
    (hOK:rawBondOK432 G U a (actualOldNativeAffineSignedStored432 h (y,i)))
    (g:Site M.val→SU2):
    actualOldLocalGaugeField432 g (actualOldNativeAffineSignedField432
      (rawPredictor432 G U a b hδQ) h) (y,i)=
    rawPredictor432 G (actualOldLocalGaugeField432 (fun x=>g (physicalParent step.L x))
      (actualOldNativeAffineSignedField432 U h)) a' b' hδQ (y,i):=by
  have he:=actualOldNativeAffineSignedT0UniformPredictor432 (hNM:=hNM) order δF δQ Cn h
    U a a' b b' hδQ hδF hF y i hOdd hSite hOK
  have hg:=actualOldNativeRawUniformParentGaugeAtThreshold432 (hNM:=hNM) T
    (fun (_:Site M.val) (x:AA)=>x) (fun (_:Link M.val) (x:BB)=>x.val)
    (fun _=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
    hδF hF g (actualOldNativeAffineSignedField432 U h) a' b' hδQ (y,i)
  calc
    _ = actualOldLocalGaugeField432 g (rawPredictor432 G (actualOldNativeAffineSignedField432 U h) a' b' hδQ) (y,i) := by
      change _ = g y * rawPredictor432 G (actualOldNativeAffineSignedField432 U h) a' b' hδQ (y,i) * (g (advance y i))⁻¹
      exact congrArg (fun x:SU2=>g y*x*(g (advance y i))⁻¹) he.symm
    _ = _ := hg
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0LocalQLaw432
