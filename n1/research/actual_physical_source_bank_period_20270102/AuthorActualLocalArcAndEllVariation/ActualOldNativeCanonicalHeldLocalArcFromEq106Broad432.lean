import ActualOldNativeCanonicalHeldLocalArcFromEq106432
import ActualOldNativeHeldFrozenLocalComponentPrice432
import ActualOldNativeCanonicalHeldLocalRelativeCopy432
import ActualOldNativeHeldFrozenPlateauLocalArc432
import ActualOldNativeHeldTreeOneUnified432
import ActualOldNativeTreeRelativeFinePlaquettesComplete432
import ActualOldNativeHeldFrozenPlateauLocalArc432
/-! Actual old Eq(10.6) receiver on the genuine canonical held
field, same actual tree, same held draw and original raw Q.
The local fine plaquettes and crossing noise are the required
H205 numerical reads; their smallness is explicit, not inferred
for an arbitrary frozen UF. Constants depend on fixed L,K but
not physical period N, and the actual tree-one identity is paid. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed R:Type}[Fintype Seed][Fintype R]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)(hδQ:δQ≤1)

theorem actualOldNativeCanonicalHeldLocalArcFromEq106Broad432
    (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (A:XuGap.Sprint19.Rows (Link N.val×Fin 3) R)(V:Config M.val)(UF:Config N.val)(g:ℝ)
    (z:ActualOldOrdinaryActiveCol432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
    (U:Config N.val)
    (hU:U=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A V UF g z)
    (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(E:Finset (Link N.val))(K:ℕ)(t Cnoise:ℝ)
    (ht:0≤t)(hCnoise:0≤Cnoise)(hK:4*step.L≤K)(hL:2≤step.L)(hM:1<M.val)
    (hPeriod:2*(2*step.L+2*K+2)+2<N.val)
    (hsmall:3*(K:ℝ)*(6*t*(2*((2*step.L+2*K+2:ℕ):ℝ)+2))<1)
    (hpass:3*(K:ℝ)*(6*t*(2*((2*step.L+2*K+2:ℕ):ℝ)+2))<δF)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hPlaquette:∀e∈E,∀x:XuGap.ActualFiniteSU2OverlapU01.Site N.val,
      nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM (physicalParent (m:=M.val) step.L e.1)))
        (toNativeSite x)≤2*step.L+2*K+2+2→∀i j:Fin 4,chord (XuGap.ActualU1GaugeAdmissionU01.plaquetteGroup U x i j)≤t)
    (hNoise:∀e∈E,crosses step.L e.1 e.2→
      let q:Link M.val:=(physicalParent (m:=M.val) step.L e.1,e.2)
      chord (V q*(rawPredictor432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM)
        T axialDecode member decode δF δQ Cn) U a b hδQ q)⁻¹)≤Cnoise*t)
    (dchart cfrozen cchart:ℝ)(χ:ℝ→ℝ)(hd:dchart≤1)(htpos:0<t)(hf:0<cfrozen)
    (hChart:actualOldNativeRelativeCopyConstant432 step.L K Cnoise*t<dchart)
    (hscale:(Real.pi/2)*actualOldNativeRelativeCopyConstant432 step.L K Cnoise≤cfrozen)
    (hχ:∀x:ℝ,0≤x→x≤1→χ x=1)(hcchart:0≤cchart)
    (hActive:∀e∈E,∀c:Fin 3,
      |actualHeldCoordinate (actualOldOrdinaryNativeWindows432 N M step.L sites r
        (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)) A g z (e,c)|≤2*cchart*t):
    let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
    let win:=actualOldOrdinaryNativeWindows432 N M step.L sites r tree
    let w:ActualFrameInput N.val:=fun q=>actualHeldCoordinate win A g z q+
      actualOldNativeCanonicalFrozenVec432 step.L sites r tree V UF dchart cfrozen t χ q
    let wloc:=actualOldNativeMarkReadRestriction432 E w
    ‖wloc‖≤max (2*cchart) cfrozen*t∧∀e∈E,
      actualOldPhysicalInsertedField432 (centeredReplica step.L V) wloc e=U e:=by
  intro tree win w wloc
  let C:=actualOldNativeRelativeCopyConstant432 step.L K Cnoise
  have hRel:∀e∈E,actualFrozenLink sites step.L r tree e=true→
      chord (UF e*((centeredReplica (n:=N.val) step.L V) e)⁻¹)≤C*t:=by
    intro e he hfr
    have h:=actualOldNativeCanonicalHeldLocalRelativeCopy432 (hNM:=hNM) T axialDecode member decode
      δF δQ Cn hδQ tag sites r A V UF g z U hU a b e K t Cnoise ht hCnoise hK hL hM hPeriod
      hsmall hpass hLift hPLen hRLen (hPlaquette e he) (hNoise e he)
    exact actualOldNativeCanonicalFrozenRelativeCopyFromHeld432 (hNM:=hNM)
      tag sites r A V UF g z U hU e C t hfr h
  let B:=max (2*cchart) cfrozen*t
  have hB:0≤B:=by
    unfold B
    exact mul_nonneg (hf.le.trans (le_max_right _ _)) ht
  have hLocal:∀e∈E,∀c:Fin 3,|w (e,c)|≤B:=by
    intro e he c
    exact actualOldNativeHeldFrozenLocalComponentPrice432 step.L sites r tree A V UF g z
      dchart cfrozen t C cchart χ hd htpos hf hcchart hChart hscale hχ e c
      (hActive e he c) (hRel e he)
  rw [hU]
  exact actualOldNativeCanonicalHeldFrozenPlateauLocalArc432 step hNM tag sites r A V UF g z
    dchart cfrozen t C χ hd htpos hf hChart hscale hχ E B hB hRel hLocal

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldLocalArcFromEq106Broad432
