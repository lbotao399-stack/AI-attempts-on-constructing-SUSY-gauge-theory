import ActualOldNativeSelectedDQWeakAbsBoundRebound432
import ActualOldNativeSameBorelSelectedDQGaugeRebound432
import ActualOldNativeAllChannelCanonicalWeightedCaps432
import ActualOldNativeSelectedGramFromMixedPhysicalRowsUnified432
import ActualOldNativeSignedAnchorEllPrice432
import ActualOldNativeAnchorEnvelopeToWeightedCaps432
import ActualOldNativeAllChannelDQCanonicalRadius432
import ActualOldNativeAllChannelGatedEnvelope432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeInverseShell851
  XuGap.Sprint19 XuGap.ActualPrincipalPathPower851 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2200000

variable {N M:ℕ+}
local instance b1Aff432N6 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1Aff432M6 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1Aff432Metric6 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
local notation "Row"=>ActualOldNativeAllChannelInputRow432 N M
local notation "Col"=>ActualOldDirectCol432 N
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable (V:Config M.val)
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Us" => fun h=>actualOldNativeAffineSignedField432 Ubar h
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance b1Aff432Nonempty6 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Qbar"=>rawPredictor432 G Ubar a b hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
  (v:ActualPhysicalRowScalars)(cut:ℕ)
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)
variable (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "sb"=>actualOldNativeAffineSelectNoise432 (hNM:=hNM) T V sites r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)
local notation "A"=>actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
    δF δQ Cn a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen
local notation "X" h:arg =>actualOldNativeAllChannelCopiedInput432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
    a b hδQ steps row v V cut h
local notation "Af" h:arg f:arg =>nativeCenteredParent (m:=M.val) step.L (actualOldNativeAffineSignedSite432 h f.1)
local notation "An" h:arg e:arg =>toNativeSite (actualOldNativeAffineSignedSite432 h e.1)
local notation "Ac" q:arg =>actualOldNativePhysicalColumnAnchor432 N M step.L q
local notation "Ra"=>actualOldNativeAllChannelRowAnchor432 N M step.L
local notation "DF" h:arg f:arg c:arg q:arg =>actualOldNativeAllChannelPhysicalDF432 (step:=step) V h f c q
local notation "DQ" h:arg e:arg c:arg q:arg =>actualOldNativeAllChannelPhysicalDQ432 (hNM:=hNM) T V h e c q

local notation "Gh" h:arg =>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn
local notation "Dh" h:arg e:arg =>actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e

include b hδQ
theorem actualOldNativeAllChannelGatedDQWeakPrice432
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (ε:ℝ)(hε:0≤ε)(hδ:0≤δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)
    (hMask:∀h e,sb h e=true→ rawSiteOK432 (Gh h) ((Us) h) e.1∧
      rawSiteOK432 (Gh h) ((Us) h) (advance e.1 e.2)∧rawBondOK432 (Gh h) ((Us) h) a e)
    (hMem:∀h e, sb h e=true→∀d:ActualFirstVariableOffsetChoice step.L step.J,member e (decode e d)=(T h).member d)
    (hWeak:∀h e,sb h e=true→∀q:Col,∃g:XuGap.ActualFiniteSU2OverlapU01.Site N.val→SU2,
      ∑d:Fin 3,(actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g ((Us) h))
        (actualOldProtectedRecordGauge432 N g (Dh h e)) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) d-
        actualFirstRecordRootedBondLinear432 (Dh h e)
          (fun f=>actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q) (f,d)))^2≤ε^2):
    ∀h e, sb h e=true→∀c q,|actualOldDirectReferenceDQValue432 N ((Us) h) (Dh h e) c q|≤
      3*(5*((step.L+8*P:ℕ):ℝ)+ε):=by
  intro h e hs c q
  obtain ⟨hL,hR,hB⟩:=hMask h e hs
  obtain ⟨g,hW⟩:=hWeak h e hs q
  have hG:=actualOldNativeSameBorelSelectedDQGauge432 (hNM:=hNM) (T h) axialDecode member decode δF δQ Cn ((Us) h) q
    g a b hδQ e c hδ hsmall hL hR hB (hMem h e hs)
  have hPair:∀i j o,(actualOrderedLiftRoute o ((Dh h e).lift j-(Dh h e).lift i)).length≤step.L+8*P:=by
    intro i j o
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    have hroute:(∑k:Fin 4,Int.natAbs (((Dh h e).lift j-(Dh h e).lift i) k))≤8*P:=by
      calc
        _≤∑k:Fin 4,2*P:=Finset.sum_le_sum (fun k _=>by
          have h1:=abs_le.mp (hLift h j k)
          have h2:=abs_le.mp (hLift h i k)
          have hh:|((Dh h e).lift j-(Dh h e).lift i) k|≤(2:ℤ)*P:=by
            change |(T h).lift j k-(T h).lift i k|≤(2:ℤ)*P
            exact abs_le.mpr ⟨by linarith,by linarith⟩
          rw [←Int.natCast_natAbs] at hh
          exact_mod_cast hh)
        _=_:=by simp <;> ring
    omega
  exact actualOldNativeSelectedDQWeakAbsBound432 N step.hL (Dh h e) ((Us) h) g q c (step.L+8*P)
    (by omega) hPair ε hε hG hW
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelGatedDQWeakPrice432
