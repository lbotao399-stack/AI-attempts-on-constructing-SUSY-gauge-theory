import ActualOldNativeRawReverseLikelihood432
import ActualOldNativeRawPredictorUniformBorel432
import ActualOldNativeRawUniformThresholdSpec432
import Mathlib.Algebra.BigOperators.Ring.Finset
/-! Actual original fixed-tag likelihood is Borel. The failed-site
eligible set is the exact finite physical axial inequality; its
cardinality is a finite measurable indicator sum, not a replacement
site law. Bond success uses the same actual Borel selected frames. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators
open MeasureTheory Set
local instance (p:Prop) : Decidable p:=Classical.propDecidable p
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

theorem actualOldNativeRawSiteEligibleClosed432(y:Site M.val)(a:TagA):
    IsClosed {U:Config N.val|rawSiteEligible432 G U y a}:=by
  unfold rawSiteEligible432
  apply isClosed_le
  · apply continuous_finset_sum
    intro e he
    exact actualOldCompactChordContinuous432.comp
      (((actualOldNativeRawAxialContinuous432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y a ((G).edgeStart y e)).mul
        (continuous_apply ((G).site y ((G).edgeStart y e),(G).edgeAxis y e))).mul
        (actualOldNativeRawAxialContinuous432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y a ((G).edgeEnd y e)).inv)
  · apply continuous_const.mul
    apply continuous_finset_sum
    intro p hp
    apply actualOldCompactChordContinuous432.comp
    let x:=((G).face y p).1
    let i:=((G).face y p).2.1
    let j:=((G).face y p).2.2
    change Continuous (fun U:Config N.val=>plaquetteGroup U x i j)
    unfold plaquetteGroup
    have h1:Continuous (fun U:Config N.val=>U (x,i)):=continuous_apply (x,i)
    have h2:Continuous (fun U:Config N.val=>U (advance x i,j)):=continuous_apply (advance x i,j)
    have h3:Continuous (fun U:Config N.val=>U (advance x j,i)):=continuous_apply (advance x j,i)
    have h4:Continuous (fun U:Config N.val=>U (x,j)):=continuous_apply (x,j)
    exact ((h1.mul h2).mul h3.inv).mul h4.inv

theorem actualOldNativeRawSiteEligibleCountBorel432(y:Site M.val):
    Measurable (fun U:Config N.val=>((Finset.univ.filter (rawSiteEligible432 G U y)).card:ℝ)):=by
  classical
  have he:(fun U:Config N.val=>((Finset.univ.filter (rawSiteEligible432 G U y)).card:ℝ))=
      fun U=>∑a:TagA,if rawSiteEligible432 G U y a then (1:ℝ) else 0:=by
    funext U
    exact Finset.natCast_card_filter _ _
  rw [he]
  exact Finset.measurable_sum _ (fun a _=>Measurable.ite
    (actualOldNativeRawSiteEligibleClosed432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y a).measurableSet
    measurable_const measurable_const)

theorem actualOldNativeRawSiteBranchWeightBorel432(y:Site M.val)(a:TagA):
    Measurable (fun U:Config N.val=>actualOldNativeRawSiteBranchWeight432 G U y a):=by
  classical
  unfold actualOldNativeRawSiteBranchWeight432
  apply Measurable.ite (actualOldNativeRawSiteOKOpen432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y).measurableSet measurable_const
  exact Measurable.ite (actualOldNativeRawSiteEligibleClosed432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y a).measurableSet
    (actualOldNativeRawSiteEligibleCountBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y).inv measurable_const

theorem actualOldNativeRawBondBranchWeightBorel432(a:Site M.val→TagA)(e:Link M.val)(b:TagB)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432):
    Measurable (fun U:Config N.val=>actualOldNativeRawBondBranchWeight432 G U a e b):=by
  classical
  have hs:=actualOldNativeUniformThresholdSpec432
  obtain ⟨hsmall,hερ,hBρ,hBπ⟩:=hs.2.2.1 δF hδF hF
  have hFrame:∀y i,Measurable (fun U:Config N.val=>rawSelectedFrame432 G U a y i):=by
    intro y i
    apply actualOldNativeRawSelectedFrameBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a y i
    intro U hOK h k hr kr hh hk
    exact actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn U y hδF
      actualOldNativeUniformRho432 hερ hsmall hBρ hBπ (hs.2.2.2 I) hOK h k hr kr hh hk
  unfold actualOldNativeRawBondBranchWeight432
  exact Measurable.ite
    (actualOldNativeRawBondOKBorel432 G a hFrame e)
    measurable_const measurable_const

theorem actualOldNativeRawReverseLikelihoodBorel432(a:Site M.val→TagA)(b:Link M.val→TagB)
    (hδF:0≤δF)(hF:δF≤actualOldNativeUniformDeltaF432)(l:Site M.val×Option (Fin 4)):
    Measurable (fun U:Config N.val=>actualOldNativeRawReverseLikelihood432 G U a b l):=by
  rcases l with ⟨y,t⟩
  cases t with
  | none=>
    unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawSiteRelativeLikelihood432
    exact measurable_const.mul (actualOldNativeRawSiteBranchWeightBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn y (a y))
  | some i=>
    unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawBondRelativeLikelihood432
    exact measurable_const.mul (actualOldNativeRawBondBranchWeightBorel432 (hNM:=hNM) T axialDecode member decode δF δQ Cn a (y,i) (b (y,i)) hδF hF)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteEligibleClosed432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteEligibleCountBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawSiteBranchWeightBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawBondBranchWeightBorel432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawReverseLikelihoodBorel432
