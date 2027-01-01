import ActualOldNativeAllChannelCanonicalFloorFromHeldPlaquettes432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualGeneratedAffineMask851
open XuGap.ActualReplicaParent851 XuGap.ActualGeneratedSeedGeometry851
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeAdjointPathLipschitz851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualReplicaPlaquette851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 6000000
local notation "H"=>ActualOldNativeAffineChannel432
local notation "idH"=>actualOldNativeAffineIdentityChannel432
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (row:ActualOrdinaryRowConstants)
local notation "cd"=>row.cdfine
local notation "κ"=>step.κ
variable (P:ℕ)
local notation "B"=>5*step.L+12*P

theorem actualOldNativeAllChannelCanonicalFloorFromSeedExterior432
    (δF δQ:ℝ)(hcd:0<cd)(hκ:0<κ)
    (hF:0<δF)(hFs:δF≤actualOldNativeRawBorelUniformThreshold432)(hQ:0<δQ)(hQs:δQ≤1):
    ∃α0:ℝ,0<α0∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],∀(hNM:N.val=step.L*M.val),
      ∀(T:H→ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I)),
      (∀i k,|(T idH).lift i k|≤(P:ℤ))→2*B+1<N.val→2*(60*B+20)+2<M.val→
      ∀(TagA TagB Seed:Type)[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB][Fintype Seed],
      ∀(axialDecode:Site M.val→TagA→I×FrameOrder)
      (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
      (Cn:ℝ)(V:Config M.val)(a:Site M.val→TagA)(β:Link M.val→TagB)
      (steps:List ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)(cut:ℕ)
      (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tag:Site M.val→FrameOrder)
      (UF:Config N.val)(dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
      (t:ℝ),
      0≤t→t≤α0→
      (∀e d,member e (decode e d)=(T idH).member d)→
      let Ubar:=centeredReplica (n:=N.val) step.L V
      let D:=actualOldNativeAffineChosenBond432 (hNM:=hNM) T V idH
      let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
      let Win:=actualOldOrdinaryNativeWindows432 N M step.L sites r tree
      ((60*B+22:ℝ)≤8*r)→
      (∀x:Site M.val,(∀s:Seed,∀y∈sites s,
        2*r<(XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (toNativeSite x) y:ℝ))→
        ∀μ ν:Fin 4,chord (plaquetteGroup V x μ ν)≤t)→
      let A:=actualOldNativeAllChannelCanonicalSelectedRows432 (hNM:=hNM) T V axialDecode member decode
        δF δQ Cn a β hQs steps row v cut sites r tag UF dchart cfrozen χfrozen
      (fullSelectedGram Win A-actualOldNativeUniformFloorLambda432 step.L B cd κ•
        (1:Matrix (ActualOldOrdinaryNativeCol432 N) (ActualOldOrdinaryNativeCol432 N) ℝ)).PosSemidef :=by
  classical
  obtain ⟨t0,ht0,hprop⟩:=actualOldNativeAllChannelCanonicalFloorFromHeldPlaquettes432
    (step:=step) (I:=I) row P δF δQ hcd hκ hF hFs hQ hQs
  refine ⟨t0,ht0,?_⟩
  intro N M ninst minst hNM T hLift hPeriod hCoarsePeriod TagA TagB Seed ia na ib nb iS axialDecode member decode Cn V a β steps v cut sites r tag UF dchart cfrozen χfrozen t ht hts hmem
  dsimp only
  intro hroom hExterior
  apply hprop N M hNM T hLift hPeriod hCoarsePeriod TagA TagB Seed axialDecode member decode Cn V a β steps v cut sites r tag UF dchart cfrozen χfrozen t ht hts hmem
  intro i hi x hx μ ν
  apply hExterior x ?_ μ ν
  intro s y hy
  letI : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
  let tree:=actualOldNativeRawLocalTreeMask432 step.L step.hL hNM tag
  have ha:actualActiveLink sites step.L r tree i.1=true:=by
    change i∈actualOldOrdinaryActiveCols432 N M step.L sites r tree at hi
    exact (Finset.mem_filter.mp hi).2
  have hf:10*r<dist (nativeCenteredParent (m:=M.val) step.L i.1.1) y:=by
    change (!tree i.1 && !actualFrozenLink sites step.L r tree i.1)=true at ha
    simp only [Bool.and_eq_true_iff,Bool.not_eq_true_eq_eq_false] at ha
    obtain ⟨htree,hf⟩:=ha
    by_contra! hh
    have hn:actualFrozenLink sites step.L r tree i.1=true:=by
      simp only [actualFrozenLink,decide_eq_true_eq]
      exact ⟨htree,s,y,hy,Or.inl hh⟩
    rw [hf] at hn
    contradiction
  have hnear:dist (nativeCenteredParent (m:=M.val) step.L i.1.1) (toNativeSite x)≤(60*B+22:ℝ):=by
    change (XuGap.ActualNativeFaceSelectorBall851.nativeSupDist (nativeCenteredParent (m:=M.val) step.L i.1.1) (toNativeSite x):ℝ)≤_
    exact_mod_cast hx
  have htri:=dist_triangle (nativeCenteredParent (m:=M.val) step.L i.1.1) (toNativeSite x) y
  change 2*r<dist (toNativeSite x) y
  linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAllChannelCanonicalFloorFromSeedExterior432
