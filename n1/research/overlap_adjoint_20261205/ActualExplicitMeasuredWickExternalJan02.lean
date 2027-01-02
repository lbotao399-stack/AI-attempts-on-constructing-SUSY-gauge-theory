import ActualExplicitStationaryMeasuredChronologyJan02
import ActualCorrectedSymWickExternalJan02

/-! The fresh direct measured historical graph has site-dependent
canonical path labels. Spin is a numerical coefficient index;
the literal external site shape rebinds the same complete labels.
The final native channel-push reduction is pending the original
historical import closure; no native replay claimed. -/
noncomputable section
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open Step17Source.Occupied.OriginalCorrectedFieldAgreementJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
open XuGap.ActualOriginalMaskFrozenCommonFineJan02
variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualExplicitIncomingExternalJan02(G:ExplicitGraphState N)(s:ActualSmoothOccupiedStep)
    (X:Paper.GaugeField N)(cut:Paper.Lattice N)
    (r:ActualStationaryLink N→List Read)(a:ℝ):
    ActualOldColorPathExternalFiber432 (explicitIncomingBank G s X cut r a) Prod.fst Prod.fst where
  shape i i' j j' hi hj:=by
    rcases i with ⟨x,u⟩
    rcases i' with ⟨x',u'⟩
    rcases j with ⟨y,v⟩
    rcases j' with ⟨y',v'⟩
    change x=x' at hi
    change y=y' at hj
    subst x';subst y'
    cases G <;> exact Equiv.refl _
  sameRead i i' j j' hi hj p:=by
    rcases i with ⟨x,u⟩
    rcases i' with ⟨x',u'⟩
    rcases j with ⟨y,v⟩
    rcases j' with ⟨y',v'⟩
    change x=x' at hi
    change y=y' at hj
    subst x';subst y'
    cases G <;> rfl
  sameLift i i' j j' hi hj p:=by
    rcases i with ⟨x,u⟩
    rcases i' with ⟨x',u'⟩
    rcases j with ⟨y,v⟩
    rcases j' with ⟨y',v'⟩
    change x=x' at hi
    change y=y' at hj
    subst x';subst y'
    cases G <;> rfl
  sameWeight i i' j j' hi hj p:=by
    rcases i with ⟨x,u⟩
    rcases i' with ⟨x',u'⟩
    rcases j with ⟨y,v⟩
    rcases j' with ⟨y',v'⟩
    change x=x' at hi
    change y=y' at hj
    subst x';subst y'
    cases G <;> rfl

variable {Key I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
def actualExplicitMeasuredMaskedWickExternalJan02
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F0:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (raw repaired assignment colRead incomingRead:Link N.val→List Read)
    (coarse:Link M.val→List Read)(z:ℂ):
    ActualOldWickPrimitiveExternal432
      (actualExplicitMeasuredMaskedBank T prior U V W assigned F0 d0 χ
        raw repaired assignment colRead incomingRead coarse z).wick:=
  let Fσ:=centeredFineOfOriginal N C.gaugeStep.L C.cutF
    (maskFrozenFine C.gaugeStep.L W U V assigned F0 d0 χ)
  let X:=centeredFineOfOriginal N C.gaugeStep.L C.cutF
    (rawColumn C.gaugeStep.L W U F0 d0 χ)
  let V1:=centeredFineOfOriginal N C.gaugeStep.L C.cutF V
  let U0:=centeredCoarseOfOriginal M C.cutC W
  let f:=actualCenteredFineCut N C.gaugeStep.L C.cutF
  let c:=actualCenteredCoarseCut M C.cutC
  let rF:=fineReadOfOriginal N C.gaugeStep.L C.cutF
    (correctedFineRead N M C.gaugeStep.L assigned F0 raw repaired assignment coarse)
  let rX:=fineReadOfOriginal N C.gaugeStep.L C.cutF colRead
  let rV:=fineReadOfOriginal N C.gaugeStep.L C.cutF incomingRead
  let rC:=coarseReadOfOriginal M C.cutC coarse
  let Gin:=explicitIncomingBank prior C.spinStep Fσ f rF C.a
  let ext:=actualExplicitIncomingExternalJan02 prior C.spinStep Fσ f rF C.a
  actualCorrectedSymSharpWickExternalJan02 C.spinHs C.spinStep X Fσ U0 f c C.η C.K C.a
    rX rF rC Gin ext V1 rV z
end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
