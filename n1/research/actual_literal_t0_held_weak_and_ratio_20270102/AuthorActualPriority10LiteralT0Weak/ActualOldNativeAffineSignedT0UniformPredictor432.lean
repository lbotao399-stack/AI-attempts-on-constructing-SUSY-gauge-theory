import ActualOldNativeAffineSignedT0PredictorSuccess432
import ActualOldNativeRawUniformThresholdSpec432
import ActualOldNativeRawSiteOKUniformUnique432
/-! Original before-L unique rooted frame and literal successful old Q
supply the full spatial signed Q on the same literal T0. No tag covariance
is assumed on failed masks. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualNativeSignedPathStokes948
noncomputable section
set_option maxHeartbeats 1500000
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
local notation "T" => actualOldNativeLiteralT0432 step.L step.J hNM order 0
variable (h:ActualOldNativeAffineChannel432)
local notation "E" => actualOldNativeAffineSignedT0Label432 step.L step.J h

theorem actualOldNativeAffineSignedT0RootPath432(U:Config N.val)(y:Site M.val)(u:I)(o:FrameOrder):
    rawRoot432 G (actualOldNativeAffineSignedField432 U h) y u o=
      rawRoot432 G U (actualOldNativeAffineSignedSite432 h y) (E u) (o.trans h.1):=by
  unfold rawRoot432
  rw [actualOldNativeAffineSignedTransportPath432,actualOldNativeAffineSignedT0Site432]
  have hr:E ((G).root y)=(G).root (actualOldNativeAffineSignedSite432 h y):=
    actualOldNativeAffineSignedT0Root432 step.L step.J h
  rw [hr]
  congr 1
  change (actualOrderedLiftRoute o (actualOldNativeT0Lift432 step.L step.J u)).map
      (actualOldNativeAffineSignedStep432 h)=
    actualOrderedLiftRoute (o.trans h.1) (actualOldNativeT0Lift432 step.L step.J (E u))
  rw [actualOldNativeAffineSignedOrderedRoute432,actualOldNativeAffineSignedT0LabelLift432]

theorem actualOldNativeAffineSignedT0SitePass432(U:Config N.val)(y:Site M.val)
    (hOK:rawSiteOK432 G U (actualOldNativeAffineSignedSite432 h y)):
    rawSiteOK432 G (actualOldNativeAffineSignedField432 U h) y:=by
  intro i j o σ
  rw [actualOldNativeAffineSignedT0RootPath432,actualOldNativeAffineSignedT0Pair432,
    actualOldNativeAffineSignedT0RootPath432]
  exact hOK (E i) (E j) (o.trans h.1) (σ.trans h.1)

theorem actualOldNativeAffineSignedT0UniformPredictor432(U:Config N.val)
    (a a':Site M.val→AA)(b b':Link M.val→BB)(hδQ:δQ≤1)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)
    (y:Site M.val)(i:Fin 4)(hOdd:step.L%2=1)
    (hSite:∀z∈({y,advance y i}:Finset (Site M.val)),
      rawSiteOK432 G U (actualOldNativeAffineSignedSite432 h z))
    (hOK:rawBondOK432 G U a (actualOldNativeAffineSignedStored432 h (y,i))):
    rawPredictor432 G (actualOldNativeAffineSignedField432 U h) a' b' hδQ (y,i)=
      actualOldNativeAffineSignedField432 (rawPredictor432 G U a b hδQ) h (y,i):=by
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδF hF
  apply actualOldNativeAffineSignedT0PredictorSuccess432 _ _ _ _ h U a a' b b' hδQ y i hOdd
  · intro z hz u
    have hp:=hSite z hz
    have hp':=actualOldNativeAffineSignedT0SitePass432 _ _ _ _ h U z hp
    apply actualOldNativeAffineSignedT0FrameSuccess432 _ _ _ _ h U a a' z hp hp' _ u
    intro f k hr kr hh hk
    exact actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T
      (fun (_:Site M.val) (x:AA)=>x) (fun (_:Link M.val) (x:BB)=>x.val)
      (fun _=>actualOldNativeT0BondDecode432 step.L step.J) δF δQ Cn
      (actualOldNativeAffineSignedField432 U h) z hδF actualOldNativeUniformRho432
      hερ hsmall hBρ hBπ (hs.2.2.2 I) hp' f k hr kr hh hk
  · exact hOK

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0RootPath432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0SitePass432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedT0UniformPredictor432
