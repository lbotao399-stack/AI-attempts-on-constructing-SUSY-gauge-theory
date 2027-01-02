import ActualGeneratedPhysicalPacketOwned432
namespace XuGap.ActualOutputBadMagnitudeCoverage851
open NativeSchwartz ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualChosenSeedSector851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualOwnerAllFlaggedMagnitude851 ActualAllFlaggedOwnerCoverage851
 ActualInnerUnionMagnitude851 ActualInnerUnionReserve851 ActualSeedOwnerCardinality851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
local instance b7LocalPhysicalMarkedMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (L:ℕ)(Sf:Finset F)(Sn:Finset B)(r:ℝ)
local notation "Bad" => actualOutputBadSites X
local notation "sites" => generatedSeedSites X L (fun x : NativeSite m=>x) Sf Sn Bad
def actualGeneratedPhysicalMarkedFaceSeed432(P:Finset C)(q:↥(flaggedOutputSet X P)):actualChosenSeeds Sf Sn Bad:=by
  classical
  let x:=toNativeSite (X.cx q.val)
  have hb:x∈Bad:=actualFlaggedFaceBaseInBad X q.val (Finset.mem_filter.mp q.property).2
  exact ⟨Sum.inr (Sum.inr x),by simp [actualChosenSeeds,hb]⟩
def actualGeneratedPhysicalMarkedOwners432(P:Finset C):Finset (originalFullSeedComponent851 sites r):=by
  classical
  exact Finset.univ.image (fun q:↥(flaggedOutputSet X P)=>originalFullSeedOwner851 sites r (actualGeneratedPhysicalMarkedFaceSeed432 X Sf Sn P q))
theorem actualGeneratedPhysicalMarkedPacketOwnedLocal432 (hr:0≤r)(P:Finset C)
    (Owners:Finset (originalFullSeedComponent851 sites r))
    (hOwners:actualGeneratedPhysicalMarkedOwners432 X L Sf Sn r P⊆Owners):
    flaggedMagnitude X P≤∑ owner∈Owners,ownedFlaggedMagnitude X (actualInnerUnionMask sites r owner) (fun f=>toNativeSite (X.cx f)):=by
  classical
  calc
    _=∑q:C,if q∈flaggedOutputSet X P then chord (X.coarseGroup q) else 0:=by
      unfold flaggedMagnitude
      have he:Finset.univ.filter (fun q:C=>q∈flaggedOutputSet X P)=flaggedOutputSet X P:=by ext q; simp
      rw [←Finset.sum_filter,he]
    _≤∑q:C,∑o∈Owners,if actualInnerUnionMask sites r o (toNativeSite (X.cx q)) then
        if X.tc<chord (X.coarseGroup q) then chord (X.coarseGroup q) else 0 else 0:=by
      apply Finset.sum_le_sum
      intro q _
      have hnonneg:∀o∈Owners,0≤(if actualInnerUnionMask sites r o (toNativeSite (X.cx q)) then
          if X.tc<chord (X.coarseGroup q) then chord (X.coarseGroup q) else 0 else 0):=by
        intro o _
        by_cases h1:actualInnerUnionMask sites r o (toNativeSite (X.cx q))=true
        · rw [if_pos h1]
          by_cases h2:X.tc<chord (X.coarseGroup q)
          · rw [if_pos h2]; exact Real.sqrt_nonneg _
          · rw [if_neg h2]
        · rw [if_neg h1]
      by_cases hq:q∈flaggedOutputSet X P
      · let q0:↥(flaggedOutputSet X P):=⟨q,hq⟩
        let s:=actualGeneratedPhysicalMarkedFaceSeed432 X Sf Sn P q0
        let own:=originalFullSeedOwner851 sites r s
        have hs:toNativeSite (X.cx q)∈sites s:=by simp [generatedSeedSites,s,actualGeneratedPhysicalMarkedFaceSeed432,q0]
        have ho:own∈Owners:=hOwners (Finset.mem_image.mpr ⟨q0,Finset.mem_univ _,rfl⟩)
        have hin:actualInnerUnionMask sites r own (toNativeSite (X.cx q))=true:=actualSeedInOwnInner sites r hr s _ hs
        have hf:X.tc<chord (X.coarseGroup q):=(Finset.mem_filter.mp hq).2
        rw [if_pos hq]
        calc
          _=(if actualInnerUnionMask sites r own (toNativeSite (X.cx q)) then if X.tc<chord (X.coarseGroup q) then chord (X.coarseGroup q) else 0 else 0):=by simp [hin,hf]
          _≤_:=Finset.single_le_sum hnonneg ho
      · rw [if_neg hq]
        exact Finset.sum_nonneg hnonneg
    _=∑o∈Owners,ownedFlaggedMagnitude X (actualInnerUnionMask sites r o) (fun f=>toNativeSite (X.cx f)):=by
      rw [Finset.sum_comm]
      simp only [ownedFlaggedMagnitudeUniv]
end
end XuGap.ActualOutputBadMagnitudeCoverage851
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualGeneratedPhysicalMarkedPacketOwnedLocal432
