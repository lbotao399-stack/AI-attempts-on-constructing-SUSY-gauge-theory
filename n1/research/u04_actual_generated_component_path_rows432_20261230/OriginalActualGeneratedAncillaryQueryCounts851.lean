import OriginalActualGeneratedOwnerModulus851
import OriginalActualGeneratedIncidentCard851
import OriginalActualOwnerBallCount851
import OriginalActualFineOwnerAncillaryCount851
import Mathlib.Tactic

/-! Actual original frozen/paired determinant/tag queries are counted
using their own true owner seed halos and exact physical coordinate
types. No independent per-owner volume count (the physical fixed
read representative and actual native seed incidence are explicit). -/
namespace XuGap.ActualGeneratedAncillaryQueryCounts851
open ActualGeneratedSeedGeometry851 ActualGeneratedOwnerModulus851
 ActualOwnerAncillaryCount851 ActualSeedOwnerCardinality851
 ActualNativeFaceSelectorBall851 NativeSchwartz ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance (m:ℕ)[NeZero m]:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed Label:Type}[Fintype Seed][Fintype Label][DecidableEq Label]

omit [DecidableEq Label] in
theorem actualRepresentativeNearOwnerBall (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)(b:ℕ)(hb:500*r≤(b:ℝ))
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset (NativeSite m))(rep:Label→NativeSite m)
    (hRep:∀ l x,x∈anchors l→dist (rep l) x≤38*r)
    (l:Label)(hl:l∈originalFullMandatoryQueries851 sites r kind anchors C0):
    rep l∈actualOwnerBallUnion sites r C0 b:=by
  classical
  obtain ⟨s,hs,x,hx,y,hy,hxy⟩:=(Finset.mem_filter.mp hl).2
  have hs':s∈nativeOwnerSeeds sites r C0:=(nativeOwnerMembership sites r C0 s).mpr hs
  have hk:dist x y≤304*r:=hxy.trans (mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr)
  have hdist:dist y (rep l)≤(b:ℝ):=by
    have ht:=dist_triangle (rep l) x y
    linarith [hRep l x hx,dist_comm y (rep l)]
  have hn:nativeSupDist y (rep l)≤b:=by
    change (nativeSupDist y (rep l):ℝ)≤(b:ℝ) at hdist
    exact_mod_cast hdist
  exact Finset.mem_biUnion.mpr ⟨s,hs',Finset.mem_biUnion.mpr ⟨y,hy,distInBall b y (rep l) hn⟩⟩

omit [Fintype Label] [DecidableEq Label] in
theorem actualFrozenRepresentativeNearOwnerBall (sites:Seed→Finset (NativeSite m))(r:ℝ)
    (C0:originalFullSeedComponent851 sites r)(b:ℕ)(hb:500*r≤(b:ℝ))
    (frozen:Finset Label)(rep:Label→NativeSite m)(l:Label)
    (hl:l∈generatedFrozenRows sites r C0 frozen rep):
    rep l∈actualOwnerBallUnion sites r C0 b:=by
  classical
  have hh:l∈frozen ∧ ∃ s,originalFullSeedOwner851 sites r s=C0 ∧
      rep l∈originalFullSeedHalo851 sites r s:=by
    simpa only [generatedFrozenRows,originalFullFrozenFor851,Finset.mem_filter] using hl
  obtain ⟨s,hs,hy⟩:=hh.2
  have hyy:(rep l∈(Finset.univ:Finset (NativeSite m)))∧∃ y∈sites s,dist (rep l) y≤500*r:=by
    simpa only [originalFullSeedHalo851,Finset.mem_filter] using hy
  obtain ⟨y,hy,hdy⟩:=hyy.2
  have hn:nativeSupDist y (rep l)≤b:=by
    have ht:dist y (rep l)≤(b:ℝ):=by rw [dist_comm]; exact hdy.trans hb
    change (nativeSupDist y (rep l):ℝ)≤(b:ℝ) at ht
    exact_mod_cast ht
  exact Finset.mem_biUnion.mpr ⟨s,(nativeOwnerMembership sites r C0 s).mpr hs,
    Finset.mem_biUnion.mpr ⟨y,hy,distInBall b y (rep l) hn⟩⟩

omit [NeZero n] in
theorem actualGeneratedFrozenCount (sites:Seed→Finset (NativeSite m))(r:ℝ)
    (C0:originalFullSeedComponent851 sites r)(b Ninc L:ℕ)(hL:0<L)(hn:n=L*m)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤Ninc)(frozen:Finset (Link n)):
    (generatedFrozenRows sites r C0 frozen (fun e=>nativeCenteredParent (m:=m) L e.1)).card≤
      L^4*4*(Ninc*(2*b+1)^4*nativeOwnerCount sites r C0):=by
  have hc:=actualFineOwnerLinksCount L hL hn (actualOwnerBallUnion sites r C0 b)
    (generatedFrozenRows sites r C0 frozen (fun e=>nativeCenteredParent (m:=m) L e.1))
    (fun e he=>actualFrozenRepresentativeNearOwnerBall sites r C0 b hb frozen
      (fun e=>nativeCenteredParent (m:=m) L e.1) e he)
  exact hc.trans (Nat.mul_le_mul_left _ (actualOwnerBallUnionCount sites r C0 b Ninc hi))

omit [NeZero n] in
theorem actualGeneratedDetCount (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)(b Ninc L:ℕ)(hL:0<L)(hn:n=L*m)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤Ninc)(anchors:Slot n→Finset (NativeSite m))
    (hRep:∀l x,x∈anchors l→dist (nativeCenteredParent (m:=m) L l.1) x≤38*r):
    (generatedDetRows sites r C0 anchors).card≤L^4*12*(Ninc*(2*b+1)^4*nativeOwnerCount sites r C0):=by
  classical
  have hc:=actualFineOwnerColorCount L hL hn (actualOwnerBallUnion sites r C0 b)
    (generatedDetRows sites r C0 anchors)
    (fun e he=>actualRepresentativeNearOwnerBall sites r hr C0 b hb (fun _=>.pairedWindowLog)
      anchors (fun e=>nativeCenteredParent (m:=m) L e.1) hRep e he)
  exact hc.trans (Nat.mul_le_mul_left _ (actualOwnerBallUnionCount sites r C0 b Ninc hi))

theorem actualGeneratedTagCount (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:0≤r)
    (C0:originalFullSeedComponent851 sites r)(b Ninc:ℕ)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤Ninc)(anchors:(NativeSite m×Option (Fin 4))→Finset (NativeSite m))
    (hRep:∀l x,x∈anchors l→dist l.1 x≤38*r):
    (generatedLikelihoodRows sites r C0 anchors).card≤5*(Ninc*(2*b+1)^4*nativeOwnerCount sites r C0):=by
  classical
  have hc:=actualPhysicalLikelihoodRosterCount (actualOwnerBallUnion sites r C0 b)
    (generatedLikelihoodRows sites r C0 anchors)
    (fun e he=>actualRepresentativeNearOwnerBall sites r hr C0 b hb (fun _=>.likelihood)
      anchors Prod.fst hRep e he)
  exact hc.trans (Nat.mul_le_mul_left _ (actualOwnerBallUnionCount sites r C0 b Ninc hi))

end
end XuGap.ActualGeneratedAncillaryQueryCounts851
#print axioms XuGap.ActualGeneratedAncillaryQueryCounts851.actualRepresentativeNearOwnerBall
#print axioms XuGap.ActualGeneratedAncillaryQueryCounts851.actualFrozenRepresentativeNearOwnerBall
#print axioms XuGap.ActualGeneratedAncillaryQueryCounts851.actualGeneratedFrozenCount
#print axioms XuGap.ActualGeneratedAncillaryQueryCounts851.actualGeneratedDetCount
#print axioms XuGap.ActualGeneratedAncillaryQueryCounts851.actualGeneratedTagCount
