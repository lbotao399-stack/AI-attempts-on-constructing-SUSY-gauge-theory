import ActualOldNativeInstalledOwnerProfile432

/-! Actual local live prerequisites of the original retained owner B.
The exact physical profile bank is installed on the same X and
chosen sectors, with true incident anchors, 300r local mandatory
rules, and exact original raw likelihood. No global sector premise. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.NativeSchwartz
 XuGap.ActualSixPhysicalRows851 XuGap.ActualInnerOwnerRefinement851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualChosenSeedSector851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q cut
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
variable {Flag:Type}[Fintype Flag][DecidableEq Flag]
variable (flag:Flag→NativeSite M.val)(Bad:Finset Flag)(r:ℝ)
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (Geo:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
    (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
variable {A H Fr De:Type}[Fintype A][Fintype H][Fintype De]
variable (o:originalFullSeedComponent851 (generatedSeedSites (registeredOrdinaryInput S step row v U Ubar W Q cut) step.L flag Sf Sn Bad) r)
variable (fine:H→RegisteredFace N.val→NativeSite M.val)(noise:H→RegisteredBond M.val→NativeSite M.val)
variable (coarse:H→RegisteredFace M.val→NativeSite M.val)(compl:H→RegisteredComplement M.val→NativeSite M.val)
variable (affine:H→A→NativeSite M.val)
variable (D:H→Rows (RegisteredFace N.val) (RegisteredBond M.val) (RegisteredFace M.val) (RegisteredComplement M.val))
variable (w:H→ℝ)(selected:H→A→Bool)(cur mean:H→A→ℝ)(β:ℂ)
variable (frozen:Finset Fr)(fsite:Fr→NativeSite M.val)(sg:ℂ)
variable (anchorsDe:De→Finset (NativeSite M.val))(detLog:De→ℂ)
variable (χ rho:ℝ→ℝ)(δ Wth cchart:ℝ)(covered bad:Site N.val→Bool)(active:Link N.val→Bool)(rlink:Link N.val→ℝ)
local notation "Pr" => ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val
local notation "anchorsPr" => actualOldNativeOwnerProfileAnchors432 X step.L covered active
local notation "profile" => actualOldNativeOwnerProfileValue432 X χ rho δ Wth cchart Sf Sn covered bad active rlink
local notation "kindPr" => actualOldNativeOwnerProfileKind432
def actualOldNativePhysicalProfileInstalledOwnerFactor432:ℂ:=
  actualOldNativePhysicalInstalledOwnerFactor432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b o
    fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe anchorsPr kindPr detLog profile

theorem actualOldNativePhysicalProfileInstalledOwnerLive432
    (hB:actualOldNativePhysicalProfileInstalledOwnerFactor432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b o
      fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe detLog χ rho δ Wth cchart covered bad active rlink≠0):
    ∀l:Pr,l∈originalFullMandatoryQueries851 (generatedSeedSites X step.L flag Sf Sn Bad) r kindPr anchorsPr o→profile l≠0:=by
  exact actualOldNativeInstalledOwnerProfileNonzero432 _ r o fine noise coarse compl affine D w selected cur mean β
    frozen fsite sg anchorsDe actualOldNativeReverseLikelihoodAnchors432 anchorsPr kindPr detLog
    (actualOldNativeRawReverseLikelihoodKey432 Geo U a b) profile hB

theorem actualOldNativePhysicalOwnerLocalSmallProfiles432
    (hB:actualOldNativePhysicalProfileInstalledOwnerFactor432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b o
      fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe detLog χ rho δ Wth cchart covered bad active rlink≠0)
    (A0:ActualInnerComponent (generatedSeedSites X step.L flag Sf Sn Bad) r)
    (hAo:A0∈actualInnerOwnersOfFull (generatedSeedSites X step.L flag Sf Sn Bad) r o)
    (hr:0≤r)(x:NativeSite M.val)
    (hx:actualInnerMask (generatedSeedSites X step.L flag Sf Sn Bad) r A0 x=true):
    (∀p:RegisteredFace N.val,∀z∈physicalFineIncident X step.L p,dist z x≤298*r →
      p∉Sf → χ ((chord ((X).fineGroup p)/(δ*(X).t))^2)≠0) ∧
    (∀p:RegisteredBond M.val,∀z∈physicalNoiseIncident X p,dist z x≤298*r →
      p∉Sn → χ ((chord ((X).noiseGroup p)/(Wth*(X).t))^2)≠0):=by
  classical
  have hLive:=actualOldNativePhysicalProfileInstalledOwnerLive432 S step row v U Ubar W Q cut Sf Sn flag Bad r Geo a b o
    fine noise coarse compl affine D w selected cur mean β frozen fsite sg anchorsDe detLog χ rho δ Wth cchart covered bad active rlink hB
  constructor
  · intro p z hz hd hp hn
    let l:Pr:=.inl p
    have hkey:l∈originalFullMandatoryQueries851 (generatedSeedSites X step.L flag Sf Sn Bad) r kindPr anchorsPr o:=by
      apply actualOldNativeInnerNearbyMandatory432 (generatedSeedSites X step.L flag Sf Sn Bad) r A0 hr o hAo x z hx kindPr anchorsPr l
      · exact hz
      · change dist z x≤300*r-2*r
        linarith
    exact hLive l hkey (by simp [l,actualOldNativeOwnerProfileValue432,hp,smallProfile,hn])
  · intro p z hz hd hp hn
    let l:Pr:=.inr (.inl p)
    have hkey:l∈originalFullMandatoryQueries851 (generatedSeedSites X step.L flag Sf Sn Bad) r kindPr anchorsPr o:=by
      apply actualOldNativeInnerNearbyMandatory432 (generatedSeedSites X step.L flag Sf Sn Bad) r A0 hr o hAo x z hx kindPr anchorsPr l
      · exact hz
      · change dist z x≤300*r-2*r
        linarith
    exact hLive l hkey (by simp [l,actualOldNativeOwnerProfileValue432,hp,smallProfile,hn])
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalProfileInstalledOwnerLive432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalOwnerLocalSmallProfiles432
