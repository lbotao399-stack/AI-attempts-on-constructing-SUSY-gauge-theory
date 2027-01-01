import Step05ActualFirstSignedLiveBoxOwn432
import ActualOldSignedFlagOwnerMagnitude432
import OriginalActualFlagWitnessShare851

/-! Original energy-component flag witness in the ACTUAL first hard2
physical family, with signed oriented coarse face and true chosen
global typed Bad(V). Same actual inner mask and physical anchor. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualInnerOwnerRefinement851 XuGap.ActualChosenSeedSector851
  XuGap.NativeSchwartz XuGap.ActualVeryLargeSeedPrice851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualOwnerAllFlaggedMagnitude851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualAffectedCoarseBoxPrice851 XuGap.ActualNativeOwnerFineCount851
  XuGap.ActualNativeOwnerRawReserve851
noncomputable section
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "RF" => RegisteredFace(N*2).val
local notation "RB" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val
local notation "K" => RegisteredFirstComplement N M
local notation "H" => ActualFirstSignedChannel432
local notation "idH" => actualFirstIdentityChannel432
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=RF)(B:=RB)(C:=C)(K:=K))
variable (Sf:Finset RF)(Sn:Finset RB)(Bad:Finset(NativeSite M.val))
local notation "Sites" => firstGeneratedSeedSites N M L cutF cutN X idH id Sf Sn Bad
variable (r:ℝ)(A:ActualInnerComponent Sites r)(h:H)
local notation "Own" => actualInnerMask Sites r A
local notation "AnchorC" => fun q:C=>actualOldSignedCoarseAnchor432 cutOut h q.1
local notation "Ac" => Finset.univ.filter (fun q:C=>Own (AnchorC q)=true)

def actualFirstInnerFlagSites432:Finset (NativeSite M.val):=Bad.filter (fun x=>Own x=true)

theorem actualFirstSignedFlagIncidenceOwn432
    (hBad:Bad=actualOutputBadSites (X idH))
    (hShape0:∀q,(X idH).cx q=q.1∧(X idH).cμ q=orderedFaceAxis q.2 0∧
      (X idH).cν q=orderedFaceAxis q.2 1)
    (hShapeh:∀q,(X h).cx q=q.1∧(X h).cμ q=orderedFaceAxis q.2 0∧
      (X h).cν q=orderedFaceAxis q.2 1)
    (hV:(X h).V=actualOldOrdinarySignedNativeField432 M cutOut (X idH).V h)
    (ht:(X h).tc=(X idH).tc)(hr:1≤r)
    (x:NativeSite M.val)(hx:x∈actualFirstInnerFlagSites432 N M L cutF cutN X Sf Sn Bad r A):
    ∃q∈Ac,(X h).tc<chord ((X h).coarseGroup q)∧dist x (AnchorC q)≤4:=by
  classical
  obtain ⟨hxBad,hxA⟩:=Finset.mem_filter.mp hx
  rw [hBad] at hxBad
  obtain ⟨f,hf,hinc⟩:=Finset.mem_biUnion.mp hxBad
  have hflag:(X idH).tc<chord ((X idH).coarseGroup f):=(Finset.mem_filter.mp hf).2
  let q:C:=(actualOldSignedNativeFaceEquiv432 cutOut h).symm f
  have hq0:actualOldSignedNativeFace432 cutOut h q=f:=(actualOldSignedNativeFaceEquiv432 cutOut h).apply_symm_apply f
  let y:=actualOldSignedNativeOrientedStart432 cutOut h q.1
  have hy:y∈actualOldPhysicalRegisteredFaceIncident432 f:=by
    rw [←hq0]
    exact actualOldSignedNativeFaceIncident432 cutOut h q
  have hdist:dist x (toNativeSite f.1)≤2:=by
    obtain ⟨h0,h1,h2⟩:=hShape0 f
    simp only [outputFaceIncident,h0,h1,h2,Finset.mem_insert,Finset.mem_singleton] at hinc
    rcases hinc with hinc|hinc|hinc|hinc
    all_goals
      rw [hinc,dist_comm]
      apply actualOldPhysicalFaceIncidentDistance432
      simp [actualOldPhysicalRegisteredFaceIncident432]
  have hd:dist x (toNativeSite y)≤4:=
    (dist_triangle _ (toNativeSite f.1) _).trans
      (add_le_add hdist (actualOldPhysicalFaceIncidentDistance432 f y hy))
  obtain ⟨s,hs⟩:=actualOldFlaggedIncidentSeed432 (X idH) Sf Sn Bad hBad Sites
    (by intro s z hz;unfold firstGeneratedSeedSites;rw [hz];rfl)
    hShape0 f hflag y hy
  have hyA:Own (toNativeSite y)=true:=
    actualOldChosenAnchorInnerMask432 Sites r A (by linarith) x (toNativeSite y) s hxA hs
      (hd.trans (by linarith))
  refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hyA⟩,?_,hd⟩
  rw [ht,actualOldRegisteredInputSignedChord432 (X idH) (X h) cutOut h hShape0 hShapeh hV,hq0]
  exact hflag

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedFlagIncidenceOwn432
