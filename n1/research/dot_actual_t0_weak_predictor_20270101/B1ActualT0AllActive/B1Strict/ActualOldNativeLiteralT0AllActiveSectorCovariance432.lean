import ActualOldNativeAllChannelLiteralT0HeldSectorScheduled432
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
set_option quotPrecheck false
set_option maxHeartbeats 3000000
variable {N M:ℕ+}
local instance coldLiteralScheduledNW946 : NeZero N.val:=⟨N.ne_zero⟩
local instance coldLiteralScheduledMW946 : NeZero M.val:=⟨M.ne_zero⟩
local instance coldLiteralScheduledMetricW946 : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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
local instance coldLiteralScheduledNonemptyW946 : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local notation "axialDecode"=>actualOldColdLiteralAxialDecode432 (M:=M) (step:=step)
local notation "member"=>actualOldColdLiteralBondMember432 (M:=M) (step:=step)
local notation "decode"=>actualOldColdLiteralBondDecode432 (M:=M) (step:=step)
variable (δF δQ Cn:ℝ)(a:PS M.val→ActualOldNativeT0AxialTag432 step.L step.J)(β:Link M.val→ActualOldNativeT0BondTag432 step.L step.J)(hδQ:δQ≤1)
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) (T idH) axialDecode member decode δF δQ Cn
local notation "Ubar"=>centeredReplica (n:=N.val) step.L V
local notation "Qbar"=>rawPredictor432 G Ubar a β hδQ
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(v:ActualPhysicalRowScalars)(cut:ℕ)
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
local instance coldLiteralScheduledActiveW946 : DecidableEq (ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree):=Classical.decEq _

local notation "Iact"=>ActualOldOrdinaryActiveCol432 N M step.L sites0 r tree
variable (y:ℝ)
include order a β in
theorem actualOldNativeLiteralT0AllActiveSectorCovariance432
    (χ:ℝ→ℝ)(aF aN A:ℝ)(haF:0<aF)(haN:0<aN)(hAF:2*aF≤A)(hAN:2*aN≤A)(hA:0≤A)
    (hχ:∀z,4≤z→χ z=0)
    (hL2:2≤step.L)
    (hGeomRadius:Classical.choose (actualOldNativeCanonicalSectorStageGeometry432 step.L P step.hL).2.2.2.2≤r)
    (hGeomPeriod:Classical.choose (actualOldNativeCanonicalSectorPeriodGeometry432 step.L P step.hL)≤M.val)
    (ε:ℝ)(hε:0<ε)(hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)
    (J:ℕ)(hHist:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (κmin:ℝ)(hmin:0<κmin)(hκhist:∀s∈steps,κmin≤s.κ)
    (hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (lam ρ:ℝ)(hρ:0<ρ)(hlamρ:ρ<lam)
    (hlamm:lam/(step.L:ℝ)≤actualOldHistUniformContourWidth432 J κmin row/4)
    (hcd:0<row.cdfine)(hκ:0<step.κ)(hy:0<y)(hM:1<M.val)
    (hSmallA:A<Classical.choose (actualOldNativeCanonicalSectorScalarThreshold432 (step:=step) (I:=IT0)
      row P (actualOldNativeCanonicalSectorStageD432 step.L P) (actualOldNativeCanonicalSectorStageK432 step.L P)
      ε δF δQ hε hcd hκ hL2 hF hFs hQ hδQ))
    (hLarge:
      let BQ:=3*(5*((step.L+8*P:ℕ):ℝ)+ε)
      let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
        actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)*Real.exp lam
      let RF:=(4:ℝ)/(step.L:ℝ)+2
      let RQ:=((5*step.L+12*P:ℕ):ℝ)/(step.L:ℝ)+2
      let F0:=12*Real.exp (lam*RF)
      let N0:=3*BQ*Real.exp (lam*RQ)
      let Kmat:=Real.sqrt (1/384:ℝ)*(Real.sqrt row.cdfine*F0+E*F0+Real.sqrt step.κ*N0)
      let B:=Kmat*(384*(36*(step.L:ℝ)^4+12))*nativeShellConstant (lam-ρ)
      let m:=actualOldNativeUniformFloorLambda432 step.L (5*step.L+12*P) row.cdfine step.κ
      let Bw:ℝ:=B^2+1
      let hm:0<m:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ).1
      let hm1:m≤1:=(actualOldNativeSelectedFloorUniformConstants432 step.L (5*step.L+12*P) row.cdfine step.κ hcd hκ).2.1
      let hB:0≤Bw:=by dsimp [Bw];positivity
      Classical.choose (actualOldNativeCanonicalCovarianceLargeWindowRadius432 step.L m ρ Bw hm hm1 hρ hB)≤r):
    ∀z:Iact→ℝ,let Uheld:=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites0 r A0 V UF (Real.sqrt y)⁻¹ z
      actualOldNativeOriginalSectorProduct432 S step row v Uheld Ubar V (rawPredictor432 G Uheld a β hδQ)
        cut Sf Sn χ aF aN≠0→((Win).cov A0).PosDef:=by
  classical
  let used:Finset Iact:=Finset.univ
  let unused:Iact→ℝ:=fun _=>0
  have hbr:=actualOldNativeAllChannelLiteralT0HeldSectorScheduled432 (hNM:=hNM) order V δF δQ Cn a β hδQ
    steps row v cut flag Sf Sn Bad tag r UF dchart cfrozen χfrozen used unused y 1
    χ aF aN A haF haN hAF hAN hA hχ hL2 hGeomRadius hGeomPeriod ε hε hF hFs hQ
    J hHist hJ κmin hmin hκhist hRow lam ρ hρ hlamρ hlamm hcd hκ hy (by norm_num) hM hSmallA hLarge
  intro z Uheld hz
  rcases hbr with h|h
  · exact h.2.1
  · let x:used→ℝ:=fun i=>z i.val
    have hc:actualHeldCompletion used x unused=z:=by
      funext i
      unfold actualHeldCompletion
      rw [dif_pos (Finset.mem_univ i)]
    have h0:=h.1 x
    simp only [hc] at h0
    exact False.elim (hz h0)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0AllActiveSectorCovariance432
