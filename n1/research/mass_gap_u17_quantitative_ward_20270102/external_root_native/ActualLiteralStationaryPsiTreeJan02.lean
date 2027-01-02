import ActualCorrectedLiteralT0ReferenceJan02
import ActualOldNativeRootedLinearMaps432
import ActualOldNativeRawLocalTreeAdditiveGauge432
import ActualOldNativeRawLocalTreeReplicaOne432
import ActualOldFlatProtectedMeanTangent432

/-! Literal current old single-grid T0 psi and tree-corrected
physical cochain. The per-site psi is root frameResponse minus
the actual J-fold mean of frameResponse, not an arbitrary constant
or an independently fitted Q1. The true rooted predictor uses
the same selected site table and exactly these two psi endpoints.
This source has not been natively replayed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {cutF:Paper.Lattice N}{V:Config M.val}
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
local notation "H"=>ActualFirstSignedChannel432

/-- The current actual site-table psi, before a bond is chosen. -/
def actualLiteralStationaryPsiJan02(h:H)(A:Cochain N.val)(y:Site M.val):ℝ:=
  actualFirstSharedSitePsi432 N M step.L step.J (T.sites h) step.hL hNM y A

def actualLiteralStationaryQrJan02(h:H)(A:Cochain N.val)(b:Link M.val):ℝ:=
  actualFirstRecordRootedBondLinear432 (T.bond h b) A

def actualLiteralStationaryQ1Jan02(h:H)(A:Cochain N.val)(b:Link M.val):ℝ:=
  actualFirstRecordCenteredQ1432 (T.bond h b) A

theorem actualLiteralStationaryQrPsiJan02(h:H)(A:Cochain N.val)(b:Link M.val):
    actualLiteralStationaryQrJan02 T h A b=
      actualLiteralStationaryQ1Jan02 T h A b+
      actualLiteralStationaryPsiJan02 T h A (advance b.1 b.2)-
      actualLiteralStationaryPsiJan02 T h A b.1:=by
  exact actualFirstSharedSiteBondPsi_eq432 N M step.L step.J
    (T.sites h) step.hL hNM b A

/-- At the flat base the shared geometry is all that enters psi:
the actual preliminary order affects neither the full pair bank
nor its normalized frameResponse. This is equality of actual
per-root expressions, not equality of independent Borel minimizers. -/
theorem actualLiteralFrameResponseOrderJan02(root:Site N.val)(lift:I→LiftVector)
    (s t:FrameOrder)(a:Cochain N.val)(x:I):
    let W:=actualOrderedFrameTable root lift s
    let W':=actualOrderedFrameTable root lift t
    frameResponse W.site W.pair W.weight a x=
      frameResponse W'.site W'.pair W'.weight a x:=by rfl

/-- The true linear Qr row at flat in the original direct protected
predictor. Its three real color inputs are arbitrary whole arrays. -/
theorem actualLiteralStationaryDirectQrTangentJan02(h:H)(b:Link M.val)
    (A:ActualFrameInput N.val)(c:Fin 3)
    (hL:(T.bond h b).zL=0)(hR:(T.bond h b).zR=0):
    colorCoeff (deriv (actualOldDirectProtectedGerm432 N (fun _=>1)
      (T.bond h b) A) 0) c=
      actualLiteralStationaryQrJan02 T h (fun e=>A (e,c)) b:=by
  exact actualOldDirectProtectedFlatRootedDQ432 N step.hL (T.bond h b) hL hR A c

/-- Actual correction on the genuine tagged tree. The nonzero
root constant is minus the same site psi of the given A. -/
def actualLiteralStationaryTreePhiJan02(h:H)(A:Cochain N.val)(x:Site N.val):ℝ:=
  -actualLiteralStationaryPsiJan02 T h A (physicalParent (m:=M.val) step.L x)-
    actualOldRawLocalTreeAddPotential432 step hNM (T.sites h).order A x

def actualLiteralStationaryTreeColumnJan02(h:H)(A:Cochain N.val):Cochain N.val:=
  A+gradient (actualLiteralStationaryTreePhiJan02 T h A)

theorem actualLiteralStationaryTreePhiRootJan02(h:H)(A:Cochain N.val)(y:Site M.val):
    actualLiteralStationaryTreePhiJan02 T h A (fineCenter step.L step.hL hNM y)=
      -actualLiteralStationaryPsiJan02 T h A y:=by
  unfold actualLiteralStationaryTreePhiJan02
  rw [fineCenterParent]
  have hzero:actualOldRawLocalTreeAddPotential432 step hNM (T.sites h).order A
      (fineCenter step.L step.hL hNM y)=0:=by
    unfold actualOldRawLocalTreeAddPotential432
    rw [actualOldNativeRawLocalRouteAtFineCenter432]
    rfl
  rw [hzero,sub_zero]

/-- Exact same rooted row on the tree correction, all actual fine
and coarse root coordinates. This discharges the hphi equality
of the original flat stationary algebra without assigning psi=0. -/
theorem actualLiteralStationaryTreeQrJan02(h:H)(A:Cochain N.val)(b:Link M.val):
    actualLiteralStationaryQrJan02 T h
      (actualLiteralStationaryTreeColumnJan02 T h A) b=
      actualLiteralStationaryQ1Jan02 T h A b:=by
  let P:=actualLiteralStationaryTreePhiJan02 T h A
  unfold actualLiteralStationaryQrJan02 actualLiteralStationaryTreeColumnJan02
  change actualFirstRecordRootedBondLinear432 (T.bond h b) (A+gradient P)=_
  rw [←actualOldRecordRootedLinearMapApply432,map_add,
    actualOldRecordRootedLinearMapApply432,actualOldRecordRootedLinearMapApply432,
    actualFirstRecordRootedBondGradient432 step.hL]
  have hqr:=actualLiteralStationaryQrPsiJan02 T h A b
  unfold actualLiteralStationaryQrJan02 at hqr
  rw [hqr]
  change actualLiteralStationaryQ1Jan02 T h A b+
    actualLiteralStationaryPsiJan02 T h A (advance b.1 b.2)-
    actualLiteralStationaryPsiJan02 T h A b.1+
    (P (fineCenter step.L step.hL hNM (advance b.1 b.2))-
      P (fineCenter step.L step.hL hNM b.1))=_
  dsimp [P]
  rw [actualLiteralStationaryTreePhiRootJan02,actualLiteralStationaryTreePhiRootJan02]
  ring

/-- The actual selected tree mask is the same old native mask.
The additional psi constant is one per cell, so the two endpoints
of every actual forest edge see the same value. -/
theorem actualLiteralStationaryTreeZeroJan02(h:H)(A:Cochain N.val)(e:Link N.val)
    (he:actualOldNativeRawLocalTreeMask432 step.L step.hL hNM
      (T.sites h).order e=true):
    actualLiteralStationaryTreeColumnJan02 T h A e=0:=by
  classical
  have hx:∃x:Site N.val,e∈actualRouteReads
      (actualOldNativeCenteredRoot432 step.L step.hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 step.L (T.sites h).order x):=by
    simpa [actualOldNativeRawLocalTreeMask432] using he
  obtain ⟨x,hx⟩:=hx
  obtain ⟨hp,hp'⟩:=actualOldRawLocalCenteredTreeReadInternal432 step hNM
    (T.sites h).order x e hx
  have hz:=actualOldRawLocalTreeAddGaugeMaskZero432 step hNM (T.sites h).order A e he
  unfold actualOldRawLocalTreeAddGauge432 actualOldRawAddGradient432 at hz
  unfold actualLiteralStationaryTreeColumnJan02 actualLiteralStationaryTreePhiJan02
  simp only [Pi.add_apply,gradient,hp,hp']
  linarith

section FreshLiteral
variable (W:Config M.val)(order:Site M.val→FrameOrder)
variable (hs:actualCorrectedLiteralCopiedFieldSeamJan02 (step:=step) cutF W)
local notation "T0" => actualCorrectedLiteralT0ReferenceJan02 (hNM:=hNM) cutF W order hs

/-- Instantiate directly on the current compiler's literal T0.
The same chosen table's root, member, pair order and all weights
are used in both sides, including the nonzero root correction. -/
theorem actualFreshLiteralStationaryTreeQrJan02(h:H)(A:Cochain N.val)(b:Link M.val):
    actualLiteralStationaryQrJan02 T0 h
      (actualLiteralStationaryTreeColumnJan02 T0 h A) b=
      actualLiteralStationaryQ1Jan02 T0 h A b:=
  actualLiteralStationaryTreeQrJan02 T0 h A b
end FreshLiteral

end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualLiteralStationaryQrPsiJan02
#print axioms Step17Source.Occupied.Marked.actualLiteralFrameResponseOrderJan02
#print axioms Step17Source.Occupied.Marked.actualLiteralStationaryDirectQrTangentJan02
#print axioms Step17Source.Occupied.Marked.actualLiteralStationaryTreePhiRootJan02
#print axioms Step17Source.Occupied.Marked.actualLiteralStationaryTreeQrJan02
#print axioms Step17Source.Occupied.Marked.actualLiteralStationaryTreeZeroJan02
#print axioms Step17Source.Occupied.Marked.actualFreshLiteralStationaryTreeQrJan02
