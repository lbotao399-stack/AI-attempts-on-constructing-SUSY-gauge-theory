import ActualOldNativeCanonicalHeldTreeAllReadsOne432
import ActualOldNativeHeldTreeOneUnified432
import ActualOldNativeTreeRelativeFinePlaquettesComplete432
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

def actualOldNativeRelativeCopyConstant432(L K:ℕ)(Cnoise:ℝ):ℝ:=
  (8*(L:ℝ)+1+50*(K:ℝ))*6*(2*((2*L+2*K+2:ℕ):ℝ)+2)+Cnoise

theorem actualOldNativeCanonicalHeldLocalRelativeCopy432
    (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (A:XuGap.Sprint19.Rows (Link N.val×Fin 3) R)(V:Config M.val)(UF:Config N.val)(g:ℝ)
    (z:ActualOldOrdinaryActiveCol432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
    (U:Config N.val)
    (hU:U=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A V UF g z)
    (a:XuGap.ActualFiniteSU2OverlapU01.Site M.val→TagA)(b:Link M.val→TagB)(e:Link N.val)(K:ℕ)(t Cnoise:ℝ)
    (ht:0≤t)(hCnoise:0≤Cnoise)(hK:4*step.L≤K)(hL:2≤step.L)(hM:1<M.val)
    (hPeriod:2*(2*step.L+2*K+2)+2<N.val)
    (hsmall:3*(K:ℝ)*(6*t*(2*((2*step.L+2*K+2:ℕ):ℝ)+2))<1)
    (hpass:3*(K:ℝ)*(6*t*(2*((2*step.L+2*K+2:ℕ):ℝ)+2))<δF)
    (hLift:∀i:I,(canonicalRoute (T.lift i)).length≤K)
    (hPLen:∀i j o,(actualOrderedLiftRoute o (T.lift j-T.lift i)).length≤K)
    (hRLen:∀i o,(actualOrderedLiftRoute o (T.lift i)).length≤K)
    (hPlaquette:∀x:XuGap.ActualFiniteSU2OverlapU01.Site N.val,
      nativeSupDist (toNativeSite (fineCenter step.L step.hL hNM (physicalParent (m:=M.val) step.L e.1)))
        (toNativeSite x)≤2*step.L+2*K+2+2→∀i j:Fin 4,chord (XuGap.ActualU1GaugeAdmissionU01.plaquetteGroup U x i j)≤t)
    (hNoise:crosses step.L e.1 e.2→
      let q:Link M.val:=(physicalParent (m:=M.val) step.L e.1,e.2)
      chord (V q*(rawPredictor432 (actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM)
        T axialDecode member decode δF δQ Cn) U a b hδQ q)⁻¹)≤Cnoise*t):
    chord (U e*((centeredReplica (n:=N.val) step.L V) e)⁻¹)≤
      actualOldNativeRelativeCopyConstant432 step.L K Cnoise*t:=by
  have hTree:∀x:XuGap.ActualFiniteSU2OverlapU01.Site N.val,∀f∈actualRouteReads
      (actualOldNativeCenteredRoot432 step.L step.hL hNM x)
      (actualOldNativeRawLocalTreeRoute432 step.L tag x),U f=1:=by
    rw [hU]
    exact actualOldNativeCanonicalHeldTreeAllReadsOne432 step hNM tag sites r A V UF g z hM
  have h:=actualOldNativeTreeRelativeFromFinePlaquettes432 (hNM:=hNM)
    T axialDecode member decode δF δQ Cn hδQ U V tag a b e K t (Cnoise*t)
    ht (mul_nonneg hCnoise ht) hK hL hPeriod hsmall hpass hTree hPlaquette hLift hPLen hRLen hNoise
  refine h.trans_eq ?_
  unfold actualOldNativeRelativeCopyConstant432
  ring

theorem actualOldNativeCanonicalFrozenRelativeCopyFromHeld432
    (tag:XuGap.ActualFiniteSU2OverlapU01.Site M.val→FrameOrder)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)
    (A:XuGap.Sprint19.Rows (Link N.val×Fin 3) R)(V:Config M.val)(UF:Config N.val)(g:ℝ)
    (z:ActualOldOrdinaryActiveCol432 N M step.L sites r
      (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag)→ℝ)
    (U:Config N.val)(hU:U=actualOldNativeCanonicalHeldRaw432 N M step hNM tag sites r A V UF g z)
    (e:Link N.val)(C t:ℝ)
    (hf:actualFrozenLink sites step.L r (actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag) e=true)
    (hRel:chord (U e*((centeredReplica (n:=N.val) step.L V) e)⁻¹)≤C*t):
    chord (UF e*((centeredReplica (n:=N.val) step.L V) e)⁻¹)≤C*t:=by
  have he:U e=UF e:=by
    rw [hU]
    simp [actualOldNativeCanonicalHeldRaw432,actualHeldNativeField,hf]
  rwa [he] at hRel
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalHeldLocalRelativeCopy432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalFrozenRelativeCopyFromHeld432
