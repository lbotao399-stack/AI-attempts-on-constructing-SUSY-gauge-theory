import Step05ActualFirstRawMIDTaggedPredictor432
import Step05ActualFirstSignedPhysicalBoxLiveOwner432
import ActualOldLocalH1LiveSite432

/-! A true local original physical H1 site query within r of a genuine typed seed is nonzero in
the SAME live owner product, hence the actual first raw MID
fallback tag (when used) is genuinely eligible. No exterior
predictor condition or repeated signed likelihood. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap XuGap.ActualGeneratedOwnerModulus851 XuGap.ActualInnerOwnerRefinement851
  XuGap.ActualSeedOwnerCardinality851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
variable (N M:ℕ+)(L J:ℕ)(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed It:Type}[Fintype Seed][Fintype It][Nonempty It][DecidableEq It]
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)(hr:0≤r)
  (A:ActualInnerComponent sites r)(o:originalFullSeedComponent851 sites r)
  (hAo:A∈actualInnerOwnersOfFull sites r o)
variable (T:ActualFirstSharedProtectedSiteTable432 N M L J (I:=It))
variable (hL:0<L)(hNM:N.val=L*M.val)
local notation "Box" => (Fin 4→Fin L)
local instance : Nonempty Box:=⟨fun _=>⟨0,hL⟩⟩
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→It×FrameOrder)
variable (member:Link M.val→TagB→It)(decode:Link M.val→(Fin J→Box)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualFirstRawMIDTaggedGeometry432 N M L J T hL hNM
  axialDecode member decode δF δQ Cn

theorem actualFirstLocalLiveH1MIDBox432(U:Paper.GaugeField(N*2))
    (a:Site M.val→TagA)(b:Link M.val→TagB)
    (hLive:∀l∈generatedLikelihoodRows sites r o (actualFirstTagAnchors432 M),
      actualFirstRawTaggedLikelihood432 N M L J cutN T hL hNM
        axialDecode member decode δF δQ Cn U a b l≠0)
    (x:NativeSite M.val)(hx:actualInnerMask sites r A x=true)
    (y:Site M.val)(hNear:dist x (toNativeSite y)≤497*r)
    (hSeed:∃s:Seed,∃z∈sites s,dist (toNativeSite y) z≤r)
    (hFail:¬rawSiteOK432 G (actualFirstRawMIDConfig432 N cutN U) y):
    rawSiteEligible432 G (actualFirstRawMIDConfig432 N cutN U) y (a y):=by
  classical
  obtain ⟨s,z,hz,hy⟩:=hSeed
  obtain ⟨v,hv,w,hw,hxw⟩:=(actualInnerMaskMem sites r A x).mp hx
  have hvO:originalFullSeedOwner851 sites r v=o:=by
    apply (nativeOwnerMembership sites r o v).mp
    have hm:v∈actualInnerSeeds sites r A:=by simp [actualInnerSeeds,hv]
    rw [←actualInnerFiberInFull sites r hr o A hAo] at hm
    exact (Finset.mem_filter.mp hm).1
  have hd:dist w z≤500*r:=by
    linarith [dist_triangle w x z,dist_triangle x (toNativeSite y) z,dist_comm w x]
  have hjoin:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r v:=by
    by_cases he:s=v
    · rw [he]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      have h1:z∈originalFullSeedHalo851 sites r s:=by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,by simp;positivity⟩
      have h2:z∈originalFullSeedHalo851 sites r v:=by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,by rw [dist_comm];exact hd⟩
      exact ⟨he,fun h=>(Finset.disjoint_left.mp h) h1 h2⟩
  let l:ActualReferenceTag M:=.frame (toNativeSite y)
  have hl:l∈generatedLikelihoodRows sites r o (actualFirstTagAnchors432 M):=by
    unfold generatedLikelihoodRows
    apply (originalFullMandatoryQueryMem851 sites r _ _ _ _).mpr
    exact ⟨s,hjoin.trans hvO,toNativeSite y,by simp [l,actualFirstTagAnchors432],
      z,hz,by simpa [OriginalShortMandatoryKind851.radius] using hy⟩
  have hn:rawReverseLikelihood432 G (actualFirstRawMIDConfig432 N cutN U) a b
      (toNativeSite y,none)≠0:=hLive l hl
  exact actualOldRawH1NonzeroEligible432 G _ a b y hn hFail

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstLocalLiveH1MIDBox432
