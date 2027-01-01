import ActualOldNativeRawFrameBondGauge432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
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

/-- True local weak gauge at each relevant endpoint, with actual complete
based-pair H0 comparison, produces the same original raw tagged compact
minimizer; no global uniqueness oracle. -/
theorem actualOldNativeSharedRawSelectedFrameWeakGauge432
    (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)(ε:ℝ)(hε:0≤ε)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 (actualOldLocalGaugeField432 g U)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)≤ε)
    (hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)
    (s:Set (FrameVec I))(hs:Convex ℝ s)
    (hbox:∀z:FrameVec I,(∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I ε)→z∈s)
    (hH:∀z∈s,‖actualFrameJacobian (actualOldLocalGaugeField432 g U)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) 0 z-frameH0‖≤(1/2:ℝ))
    (i:I):
    rawSelectedFrame432 G (actualOldLocalGaugeField432 g U) a y i=
      g ((G).site y ((G).root y))*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹:=by
  apply actualOldNativeSharedRawSelectedFrameGauge432
  intro _ h k hr kr hh hk
  exact actualOldNativeSharedRawRootedMinUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    (actualOldLocalGaugeField432 g U) y (T.order y) ε hε hW hsmall s hs hbox hH h k hr kr hh hk

theorem actualOldNativeSharedRawBondWeakGauge432
    (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδ:(G).δQ≤1)
    (e:Link M.val)(ε:ℝ)(hε:0≤ε)
    (hsmall:actualOldCompactWeakLogBound432 I ε<Real.pi)
    (s:Site M.val→Set (FrameVec I))
    (hW:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i j o,chord
      (actualOldOrderedCompactBasedPair432 (actualOldLocalGaugeField432 g U)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) i j o)≤ε)
    (hs:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),Convex ℝ (s y))
    (hbox:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀z:FrameVec I,
      (∀p:FrameSlot I,|z p|≤actualOldCompactWeakLogBound432 I ε)→z∈s y)
    (hH:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀z∈s y,
      ‖actualFrameJacobian (actualOldLocalGaugeField432 g U)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) T.lift (T.order y)) 0 z-frameH0‖≤(1/2:ℝ)):
    rawPredictor432 G (actualOldLocalGaugeField432 g U) a b hδ e=
      g (fineCenter step.L step.hL hNM e.1)*rawPredictor432 G U a b hδ e*
        (g (fineCenter step.L step.hL hNM (advance e.1 e.2)))⁻¹:=by
  have hF:∀y∈({e.1,advance e.1 e.2}:Finset (Site M.val)),∀i:I,
      rawSelectedFrame432 G (actualOldLocalGaugeField432 g U) a y i=
      g ((G).site y ((G).root y))*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹:=by
    intro y hy i
    exact actualOldNativeSharedRawSelectedFrameWeakGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      g U a y ε hε (hW y hy) hsmall (s y) (hs y hy) (hbox y hy) (hH y hy) i
  have hc:=actualOldNativeSharedRawConnectorGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    g U a e (hF e.1 (by simp)) (hF (advance e.1 e.2) (by simp))
  have hh:=actualOldNativeSharedRawBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a b hδ e hc
  rw [actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e.1,
    actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (advance e.1 e.2)] at hh
  exact hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawBondWeakGauge432
