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
  XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualRepairCompatiblePair851
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 2200000

variable {N M:ℕ+}
local instance b1Aff432N4 : NeZero N.val:=⟨N.ne_zero⟩
local instance b1Aff432M4 : NeZero M.val:=⟨M.ne_zero⟩
local instance b1Aff432Metric4 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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
local instance b1Aff432Nonempty4 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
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

theorem actualOldNativeAllChannelCanonicalWeightedCaps432
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (P:ℕ)(hLift:∀h i k,|(T h).lift i k|≤(P:ℤ))
    (lam ρ BQ:ℝ)(hρ:0≤ρ)(hlamρ:ρ<lam)(hBQ:0≤BQ)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (hD:∀h e, sb h e=true→∀c q,|actualOldDirectReferenceDQValue432 N ((Us) h)
      (actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e) c q|≤BQ):
    let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
      actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
    let RF:=(4:ℝ)/(step.L:ℝ)+2
    let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
    let F0:=12*Real.exp (lam*RF)
    let N0:=3*BQ*Real.exp (lam*RQ)
    let K:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
    let B:=K*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
    0≤B∧
      (∀i:Row,∑q:Col,|(A).L i q| *Real.exp (ρ*dist (Ra i) (Ac q))≤B)∧
      (∀q:Col,∑i:Row,|(A).L i q| *Real.exp (ρ*dist (Ra i) (Ac q))≤B):=by
  intro E RF RQ F0 N0 K B
  have hlam:0≤lam:=by linarith
  obtain ⟨hw,hKc,_,_⟩:=actualOldUniformEllCover432 J steps hA hJ κmin hmin hκ row hRow
  have hE:0≤E:=by unfold E actualOldNativeLiftGeom432;positivity
  have hF:∀h (f:RegisteredFace N.val) (q:Col),actualOldNativeAffineSignedStoredInv432 h q.1∈actualOldOrdinaryFacePotential432 f→
      dist (Af h f) (Ac q)≤RF:=by
    intro h f q hq
    exact actualOldNativeAllChannelDFSupportRadius432 step.L step.hL hNM h f 0 0 q hq
  have hN:∀h (e:Link M.val)(q:Col),let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V h e
      actualOldNativeAffineSignedStoredInv432 h q.1∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis→
      dist (An h e) (Ac q)≤RQ:=by
    intro h e q
    dsimp only
    intro hq
    exact actualOldNativeAllChannelDQCanonicalRadius432 (hNM:=hNM) T V P hLift h e 0 q hq
  have hEll:∀h f c,∑u:RegisteredFace N.val×Fin 3,|(X h).ell (f,c) u| *
      Real.exp (lam*dist (Af h f) (Af h u.1))≤E:=by
    intro h f c
    exact actualOldNativeSignedAnchorEllWeightedRow432 J steps hA hJ κmin hmin hκ row hRow step hNM v
      ((Us) h) ((Us) h) (actualOldNativeAffineSignedField432 V h) (actualOldNativeAffineSignedField432 Qbar h) cut
      lam hlam hlamm h f c
  have hp:∀i:Row,∀q:Col,|(A).L i q|≤K*Real.exp (-lam*dist (Ra i) (Ac q)):=
    actualOldNativeAllChannelCanonicalGatedEnvelope432 (hNM:=hNM) T V axialDecode member decode δF δQ Cn
      a b hδQ steps row v cut sites r tag UF dchart cfrozen χfrozen lam E BQ RF RQ hlam hE hBQ hF hN hD hEll
  have hK:0≤K:=by unfold K F0 N0;positivity
  exact actualOldNativeAnchorEnvelopeToWeightedCaps432 N M step.L step.hL hNM A lam ρ K hρ hlamρ hK hp

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalWeightedCaps432
