import ActualOldNativeRawSiteOKUniformUnique432
import ActualOldNativeRawFrameBondGauge432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators Matrix.Norms.Operator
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

variable (ρ:ℝ)(hδF:0≤δF)(hερ:δF<ρ)(hsmall:3*δF<1)
variable (hBρ:actualOldNativeUniformLogBound432 δF<ρ)
variable (hBπ:actualOldNativeUniformLogBound432 δF<Real.pi)
variable (hcap:∀A:ActualOldBasedMatrixBank432 I,∀z:FrameVec I,
    ‖A-actualOldBasedFlatBank432 (I:=I)‖<ρ→‖z‖<ρ→
    ‖actualOldBasedJacobian432 A z-frameH0‖≤1/2)

include ρ hδF hερ hsmall hBρ hBπ hcap
theorem actualOldNativeSharedRawUniformFrameGauge432
    (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(y:Site M.val)(i:I):
    rawSelectedFrame432 G (actualOldLocalGaugeField432 g U) a y i=
      g ((G).site y ((G).root y))*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹:=by
  apply actualOldNativeSharedRawSelectedFrameGauge432
  intro hOK h k hr kr hh hk
  exact actualOldNativeRawSiteOKUniformUnique432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    (actualOldLocalGaugeField432 g U) y hδF ρ hερ hsmall hBρ hBπ hcap hOK h k hr kr hh hk

theorem actualOldNativeSharedRawUniformBondGauge432
    (g:Site N.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val):
    rawPredictor432 G (actualOldLocalGaugeField432 g U) a b hδQ e=
      g (fineCenter step.L step.hL hNM e.1)*rawPredictor432 G U a b hδQ e*
        (g (fineCenter step.L step.hL hNM (advance e.1 e.2)))⁻¹:=by
  have hF:∀y:Site M.val,∀i:I,
      rawSelectedFrame432 G (actualOldLocalGaugeField432 g U) a y i=
      g ((G).site y ((G).root y))*rawSelectedFrame432 G U a y i*(g ((G).site y i))⁻¹:=
    fun y i=>actualOldNativeSharedRawUniformFrameGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
      ρ hδF hερ hsmall hBρ hBπ hcap g U a y i
  have hc:=actualOldNativeSharedRawConnectorGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    g U a e (hF e.1) (hF (advance e.1 e.2))
  have hh:=actualOldNativeSharedRawBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn g U a b hδQ e hc
  rw [actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn e.1,
    actualOldNativeSharedRawRootRead432 (hNM:=hNM) T axialDecode member decode δF δQ Cn (advance e.1 e.2)] at hh
  exact hh

-- Same actual raw predictor in the parent gauge, on the physical coarse field.
theorem actualOldNativeSharedRawUniformParentGauge432
    (g:Site M.val→SU2)(U:Config N.val)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (e:Link M.val):
    actualOldLocalGaugeField432 g (rawPredictor432 G U a b hδQ) e=
      rawPredictor432 G (actualOldLocalGaugeField432 (fun x=>g (physicalParent step.L x)) U) a b hδQ e:=by
  have hh:=actualOldNativeSharedRawUniformBondGauge432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
    ρ hδF hερ hsmall hBρ hBπ hcap (fun x=>g (physicalParent step.L x)) U a b hδQ e
  change _=g (physicalParent step.L (fineCenter step.L step.hL hNM e.1))*rawPredictor432 G U a b hδQ e*
      (g (physicalParent step.L (fineCenter step.L step.hL hNM (advance e.1 e.2))))⁻¹ at hh
  rw [fineCenterParent,fineCenterParent] at hh
  exact hh.symm

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawUniformBondGauge432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSharedRawUniformParentGauge432
