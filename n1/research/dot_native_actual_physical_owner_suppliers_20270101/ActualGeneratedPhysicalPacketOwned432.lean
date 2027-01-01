import OriginalActualOutputBadMagnitudeCoverage851
import OriginalActualGeneratedAffineMask851

/-! Exact physical output-face magnitude and no-inner geometry on the
actual generated chosen roster, independent of the heavy historical
signed table graph. The fixed reference physical X gives literal Bad(V)
and physical typed sites; each output flagged face occurs once in its
real full owner. The no-inner receipt uses the true selected row rule
and physical read potential/anchor reach. The shared T/Geo registration
must identify its actual rows with these exact definitions. -/
namespace XuGap.ActualOutputBadMagnitudeCoverage851
open NativeSchwartz ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualChosenSeedSector851 ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualOwnerAllFlaggedMagnitude851 ActualAllFlaggedOwnerCoverage851
 ActualInnerUnionMagnitude851 ActualInnerUnionReserve851 ActualSeedOwnerCardinality851
 ActualGeneratedAffineMask851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C] {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (L:ℕ)(Sf:Finset F)(Sn:Finset B)(r:ℝ)
local notation "Bad" => actualOutputBadSites X
local notation "sites" => generatedSeedSites X L (fun x : NativeSite m=>x) Sf Sn Bad

/-- True actual original physical packet read, no crowding from signed
channels, and no new packet magnitude oracle. -/
theorem actualGeneratedPhysicalPacketOwned432 (hr:0≤r)(P:Finset C):
    letI:=Classical.decEq (originalFullSeedComponent851 sites r)
    flaggedMagnitude X P≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 sites r),
      ownedFlaggedMagnitude X (actualInnerUnionMask sites r owner) (fun f=>toNativeSite (X.cx f)):=by
  classical
  apply actualPacketMagnitudeOwned X sites r hr (fun f=>toNativeSite (X.cx f)) P
  intro f hf
  exact actualOutputFlagChosenCoverage X Sf Sn Bad rfl sites
    (fun s x hx=>by simp [generatedSeedSites,hx]) f hf

theorem actualGeneratedPhysicalOwnerMagnitudeNonneg432
    (owner:originalFullSeedComponent851 sites r):
    0≤ownedFlaggedMagnitude X (actualInnerUnionMask sites r owner) (fun f=>toNativeSite (X.cx f)):=by
  unfold ownedFlaggedMagnitude flaggedMagnitude
  exact Finset.sum_nonneg (fun _ _=>Real.sqrt_nonneg _)

/-- The exact generated selected row rule forbids inner affine
subtractions on the original same physical owner, when its true
registered support reach is at most b. Applies to each signed row
after the physical orientation map supplies its anchor. -/
theorem actualGeneratedPhysicalNoInner432 {Row:Type}(b:ℝ)(hb:2*r≤10*r-b)
    (tree:Link n→Bool)(potential:Row→Finset (Link n))(anchor:Row→NativeSite m)
    (hReach:∀p e,e∈potential p→dist (anchor p) (nativeCenteredParent (m:=m) L e.1)≤b):
    ∀owner:originalFullSeedComponent851 sites r,∀p:Row,
      actualInnerUnionMask sites r owner (anchor p)=true→
      actualGeneratedSelectedRow sites L r tree potential p=false:=by
  intro owner p hp
  exact actualSelectedNoInner sites L r b hb tree potential anchor hReach owner p hp

/-- Same actual generated owner count nonempty, not a per-owner
extra cardinal assumption. -/
theorem actualGeneratedPhysicalOwnerCountPos432 (owner:originalFullSeedComponent851 sites r):
    0<nativeOwnerCount sites r owner:=by
  apply nativeOwnerNonempty sites r owner
  exact owner.ind (fun s=>⟨s,rfl⟩)

end
end XuGap.ActualOutputBadMagnitudeCoverage851
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualGeneratedPhysicalPacketOwned432
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualGeneratedPhysicalOwnerMagnitudeNonneg432
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualGeneratedPhysicalNoInner432
#print axioms XuGap.ActualOutputBadMagnitudeCoverage851.actualGeneratedPhysicalOwnerCountPos432
