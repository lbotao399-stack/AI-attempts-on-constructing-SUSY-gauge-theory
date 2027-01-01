import ActualOldNativeLiteralT0C3HeldSectorScheduled432
import ActualOldNativeLiteralT0C3NumericalAdmission432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualOldReverseRawTaggedPredictor432
open Matrix MeasureTheory XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualNativeInverseShell851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 3000000
variable {N M:ℕ+}
local instance coldLiteralC3AdmitN : NeZero N.val:=⟨N.ne_zero⟩
local instance coldLiteralC3AdmitM : NeZero M.val:=⟨M.ne_zero⟩
local instance coldLiteralC3AdmitMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "PS"=>XuGap.ActualFiniteSU2OverlapU01.Site
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local notation "IT0"=>ActualOldNativeT0Label432 step.L step.J
local notation "TagA0"=>ActualOldNativeT0AxialTag432 step.L step.J
local notation "TagB0"=>ActualOldNativeT0BondTag432 step.L step.J
local instance : Nonempty TagB0:=actualOldNativeT0BondTagNonempty432 step.L step.J step.hL
variable (order:PS M.val→FrameOrder)(V:Config M.val)
local notation "T"=>actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order
local notation "P"=>actualOldNativeT0Radius432 step.L step.J
local instance coldLiteralC3AdmitNonempty : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local notation "axialDecode"=>actualOldColdLiteralAxialDecode432 (M:=M) (step:=step)
local notation "member"=>actualOldColdLiteralBondMember432 (M:=M) (step:=step)
local notation "decode"=>actualOldColdLiteralBondDecode432 (M:=M) (step:=step)
variable (δF δQ Cn:ℝ)(a:PS M.val→ActualOldNativeT0AxialTag432 step.L step.J)(β:Link M.val→ActualOldNativeT0BondTag432 step.L step.J)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(J:ℕ)(κmin Dcost:ℝ)(hmin:0<κmin)(v:ActualPhysicalRowScalars)(cut:ℕ)
local notation "row"=>actualOldNativeC3CompleteScheduledRow432 J step.J κmin Dcost
local notation "hcd"=>actualOldNativeC3ScheduledFineCdPositive432 J step.J κmin Dcost hmin
local notation "S"=>actualOldDiagonalHistory432 steps
local notation "Xbar"=>registeredOrdinaryInput S step row v Ubar Ubar V Qbar cut
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))(Bad:Finset Flag)
local notation "sites0"=>generatedSeedSites Xbar step.L flag Sf Sn Bad
variable (tag:PS M.val→FrameOrder)(r:ℝ)
local notation "tree"=>actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "A0"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
  δF δQ Cn a β hδQ steps row v cut sites0 r tag UF dchart cfrozen χfrozen
local notation "Col"=>ActualOldDirectCol432 N
local notation "AA"=>A0
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M step.L sites0 r tree
local instance coldLiteralC3AdmitActive : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _
variable (used:Finset (ActualOldOrdinaryActiveCol432 N M step.L
  (generatedSeedSites (registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin Dcost) v
    (centeredReplica (n:=N.val) step.L V) (centeredReplica (n:=N.val) step.L V) V
    (rawPredictor432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order actualOldNativeAffineIdentityChannel432)
      (actualOldColdLiteralAxialDecode432 (M:=M) (step:=step))
      (actualOldColdLiteralBondMember432 (M:=M) (step:=step))
      (actualOldColdLiteralBondDecode432 (M:=M) (step:=step)) δF δQ Cn)
      (centeredReplica (n:=N.val) step.L V) a β hδQ) cut) step.L flag Sf Sn Bad)
  r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)))
variable (unused:ActualOldOrdinaryActiveCol432 N M step.L
  (generatedSeedSites (registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step (actualOldNativeC3CompleteScheduledRow432 J step.J κmin Dcost) v
    (centeredReplica (n:=N.val) step.L V) (centeredReplica (n:=N.val) step.L V) V
    (rawPredictor432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (actualOldNativeAllChannelLiteralT0432 (N:=N) (M:=M) (step:=step) (hNM:=hNM) order actualOldNativeAffineIdentityChannel432)
      (actualOldColdLiteralAxialDecode432 (M:=M) (step:=step))
      (actualOldColdLiteralBondMember432 (M:=M) (step:=step))
      (actualOldColdLiteralBondDecode432 (M:=M) (step:=step)) δF δQ Cn)
      (centeredReplica (n:=N.val) step.L V) a β hδQ) cut) step.L flag Sf Sn Bad)
  r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)(y a0:ℝ)
local notation "Uheld" x:arg =>actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF
  (Real.sqrt y)⁻¹ (actualHeldCompletion used x unused)
local notation "Qheld" x:arg =>rawPredictor432 G (Uheld x) a β hδQ
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites0 r tree
local notation "mu"=>actualOldNativeUsedSelectedRealGaussian432 Win A0 used y a0
include order a β in
theorem actualOldNativeLiteralT0C3HeldSectorWithAdmission432
    (χ:ℝ→ℝ)(aF aN gbar:ℝ)
    (hχ:∀z,4≤z→χ z=0)
    (hL2:2≤step.L)
    (hGeomPeriod:Classical.choose (actualOldNativeCanonicalSectorPeriodGeometry432 step.L P step.hL)≤M.val)
    (ε:ℝ)(hε:0<ε)(hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)
    (hHist:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hκhist:∀s∈steps,κmin≤s.κ)
    (lam ρ:ℝ)(hρ:0<ρ)(hlamρ:ρ<lam)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (hκ:0<step.κ)(hy:0<y)(ha0:0<a0)(hM:1<M.val)
    (hNum:actualOldNativeLiteralT0C3NumericalAdmission432 (step:=step)
      J κmin Dcost hmin ε δF δQ lam ρ hε hκ hL2 hF hFs hQ hδQ hρ r gbar aF aN):
    let Psec:=fun x:used→ℝ=>actualOldNativeOriginalSectorProduct432 S step row v (Uheld x) Ubar V (Qheld x)
      cut Sf Sn χ aF aN
    ((∃x:used→ℝ,Psec x≠0)∧((Win).cov A0).PosDef∧IsProbabilityMeasure mu)∨
      ((∀x:used→ℝ,Psec x=0)∧(∀F:(used→ℝ)→ℝ,∀x,F x*Psec x=0)∧
       ∀ν:Measure (used→ℝ),∀F:(used→ℝ)→ℝ,(∫x,F x*Psec x∂ν)=0)  :=by
  obtain ⟨hA,hSmallA,hGeomRadius,hLarge,haF,haN,hAF,hAN⟩:=hNum
  exact actualOldNativeLiteralT0C3HeldSectorScheduled432 (hNM:=hNM)
    order V δF δQ Cn a β hδQ steps J κmin Dcost hmin v cut flag Sf Sn Bad tag r UF dchart cfrozen χfrozen
    used unused y a0 χ aF aN (gbar^((49:ℝ)/50)) haF haN hAF hAN hA hχ hL2
    hGeomRadius hGeomPeriod ε hε hF hFs hQ hHist hJ hκhist lam ρ hρ hlamρ hlamm hκ hy ha0 hM hSmallA hLarge
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0C3HeldSectorWithAdmission432
