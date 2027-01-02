import ActualOldOwnerAncillaryCountDelay432
import ActualOldNativeMandatoryProfileAnchorDiameter432
import ActualOldNativeInstalledOwnerProfile432
import OriginalActualGeneratedIncidentCard851

/-! True physical canonical determinant/frozen/likelihood label counts.
The original determinant label is one link (three-color trace already
grouped), frozen label one link, and exact likelihood key NativeSite ×
Option(Fin4), five per coarse site. Actual generated incidence ≤4.
No fitted cardinality callback. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedOwnerModulus851 XuGap.ActualGeneratedAncillaryQueryCounts851
  XuGap.ActualOwnerAncillaryCount851 XuGap.ActualSeedOwnerCardinality851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualReplicaPlaquette851
  XuGap.NativeSchwartz XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualChosenSeedSector851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed:Type}[Fintype Seed]

theorem actualOldNativeCanonicalLikelihoodRepresentative432(r:ℝ)(hr:1≤r)
    (l:ActualOldNativeReverseLikelihoodKey432 m)(x:NativeSite m)
    (hx:x∈actualOldNativeReverseLikelihoodAnchors432 l):
    dist l.1 x≤38*r:=by
  rcases l with ⟨y,o⟩
  cases o with
  | none=>simp [actualOldNativeReverseLikelihoodAnchors432] at hx;subst x;simp;linarith
  | some j=>
    simp only [actualOldNativeReverseLikelihoodAnchors432,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · simp;linarith
    · have h:=actualOldNativeMandatoryCoarseAdvanceDist432 (fromNativeSite y) j
      have he:toNativeSite (fromNativeSite y)=y:=by
        funext k
        exact fromNativeSiteCoord y k
      rw [he] at h
      exact h.trans (by linarith)

theorem actualOldNativeCanonicalAncillaryCounts432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (owner:originalFullSeedComponent851 sites r)(b Ninc L:ℕ)(hL:0<L)(hn:n=L*m)
    (hb:500*r≤(b:ℝ))(hi:∀s,(sites s).card≤Ninc)(frozen:Finset (Link n)):
    ((generatedFrozenRows sites r owner frozen (fun e=>nativeCenteredParent (m:=m) L e.1)).card:ℝ)≤
      actualOldOwnerAuxPhysicalCount432 L b Ninc*(nativeOwnerCount sites r owner:ℝ) ∧
    ((generatedDetRows sites r owner (actualOldNativeDetPhysicalAnchors432 (n:=n) (m:=m) L)).card:ℝ)≤
      actualOldOwnerAuxPhysicalCount432 L b Ninc*(nativeOwnerCount sites r owner:ℝ) ∧
    ((generatedLikelihoodRows sites r owner actualOldNativeReverseLikelihoodAnchors432).card:ℝ)≤
      actualOldOwnerAuxTagCount432 b Ninc*(nativeOwnerCount sites r owner:ℝ):=by
  obtain ⟨hf,hd⟩:=actualOldOwnerPhysicalAuxCounts432 sites r hr owner b Ninc L hL hn hb hi frozen
  refine ⟨hf,hd,?_⟩
  have ht:=actualGeneratedTagCount sites r (by linarith) owner b Ninc hb hi
    actualOldNativeReverseLikelihoodAnchors432 (actualOldNativeCanonicalLikelihoodRepresentative432 r hr)
  unfold actualOldOwnerAuxTagCount432
  exact_mod_cast (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ht)

variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
variable (Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite m))(r:ℝ)(L:ℕ)
/-- Actual original generated sites; type is literal same chosen seed roster.
The four-site incidence bound is independent of which actual Bad subset was chosen. -/
theorem actualOldNativeCanonicalGeneratedAncillaryCountsSameSites432
    (sites:↥(actualChosenSeeds Sf Sn Bad)→Finset (NativeSite m))
    (hSites:sites=generatedSeedSites X L (fun x:NativeSite m=>x) Sf Sn Bad)
    (b:ℕ)(hr:1≤r)(hL:0<L)(hn:n=L*m)(hb:500*r≤(b:ℝ))
    (owner:originalFullSeedComponent851 sites r)(frozen:Finset (Link n)):
    ((generatedFrozenRows sites r owner frozen (fun e=>nativeCenteredParent (m:=m) L e.1)).card:ℝ)≤
      actualOldOwnerAuxPhysicalCount432 L b 4*(nativeOwnerCount sites r owner:ℝ) ∧
    ((generatedDetRows sites r owner (actualOldNativeDetPhysicalAnchors432 (n:=n) (m:=m) L)).card:ℝ)≤
      actualOldOwnerAuxPhysicalCount432 L b 4*(nativeOwnerCount sites r owner:ℝ) ∧
    ((generatedLikelihoodRows sites r owner actualOldNativeReverseLikelihoodAnchors432).card:ℝ)≤
      actualOldOwnerAuxTagCount432 b 4*(nativeOwnerCount sites r owner:ℝ):=by
  have hi(s:↥(actualChosenSeeds Sf Sn Bad)):(sites s).card≤4:=by
    rw [hSites]
    exact actualGeneratedIncidentCard X L (fun x:NativeSite m=>x) Sf Sn Bad s
  exact actualOldNativeCanonicalAncillaryCounts432 sites r hr owner b 4 L hL hn hb hi frozen
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalAncillaryCounts432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalGeneratedAncillaryCountsSameSites432
