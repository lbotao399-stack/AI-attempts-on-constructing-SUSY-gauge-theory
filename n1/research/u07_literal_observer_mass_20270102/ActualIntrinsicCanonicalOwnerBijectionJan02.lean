import ActualIntrinsicOwnerChartJan02
import ActualIntrinsicSeedGeometryStaticJan02
import ActualCrossPrimaryOwnerFactorJan02

/-! Actual canonical local owner reindex across two held
configurations and distinct actual selected seed subtypes.
Each requested raw owner key has its true original complete
selected seed set, so the original finite mandatory product
is reindexed exactly once (not by numeric values). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.ExplicitGaugeOwnerOptionalJan02
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualOutputBadMagnitudeCoverage851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{Read J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C"=>S.template.common
variable (V V' Qcopy Qcopy':Config M.val)(v:ActualPhysicalRowScalars)(cut:ℕ)
variable (q:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (r:ℝ)
local notation "RawSeed"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
variable (keys:Finset (Finset RawSeed))
local notation "B0"=>actualIntrinsicCanonicalOwnerRosterJan02 S V v cut Qcopy q r keys
local notation "B1"=>actualIntrinsicCanonicalOwnerRosterJan02 S V' v cut Qcopy' q r keys
local notation "R0"=>actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r
local notation "R1"=>actualIntrinsicCanonicalOwnerRawJan02 S V' v cut Qcopy' q r
variable (h0:actualIntrinsicCanonicalOwnerPresenceJan02 S V v cut Qcopy q r keys)
variable (h1:actualIntrinsicCanonicalOwnerPresenceJan02 S V' v cut Qcopy' q r keys)

/-- Exact equivalence of each actual canonical local owner
subtype with the fixed immutable physical raw owner key set.
No equality of the full actual seed subtype is required. -/
def actualIntrinsicCanonicalOwnerKeyEquivJan02:↥B0≃↥keys:=by
  classical
  refine Equiv.ofBijective (fun o=>⟨R0 o.val,?_⟩) ⟨?_,?_⟩
  · rw [←h0]
    exact Finset.mem_image.mpr ⟨o.val,o.property,rfl⟩
  · intro a b hab
    apply Subtype.ext
    exact actualIntrinsicCanonicalOwnerRawInjectiveJan02 S V v cut Qcopy q r keys
      a.val b.val a.property (congrArg Subtype.val hab)
  · intro k
    have hk:k.val∈B0.image R0:=by
      rw [h0]
      exact k.property
    obtain ⟨o,ho,he⟩:=Finset.mem_image.mp hk
    exact ⟨⟨o,ho⟩,Subtype.ext he⟩

def actualIntrinsicCanonicalOwnerCrossEquivJan02:↥B0≃↥B1:=
  (actualIntrinsicCanonicalOwnerKeyEquivJan02 S V Qcopy v cut q r keys h0).trans
    (actualIntrinsicCanonicalOwnerKeyEquivJan02 S V' Qcopy' v cut q r keys h1).symm

theorem actualIntrinsicCanonicalOwnerCrossRawJan02(o:↥B0):
    R0 o.val=R1 (actualIntrinsicCanonicalOwnerCrossEquivJan02 S V V' Qcopy Qcopy'
      v cut q r keys h0 h1 o).val:=by
  let e0:=actualIntrinsicCanonicalOwnerKeyEquivJan02 S V Qcopy v cut q r keys h0
  let e1:=actualIntrinsicCanonicalOwnerKeyEquivJan02 S V' Qcopy' v cut q r keys h1
  have h:=congrArg Subtype.val (e1.apply_symm_apply (e0 o))
  exact h.symm


local notation "X" V Q=>actualExplicitCopiedInputQJan02 S.template V v cut Q actualFirstIdentityChannel432
local notation "SeedAt" V Q=>actualChosenSeeds q.fineYes q.noiseYes (actualOutputBadSites (X V Q))
local notation "sitesAt" V Q=>generatedSeedSites (X V Q) C.gaugeStep.L (id:NativeSite M.val→NativeSite M.val)
  q.fineYes q.noiseYes (actualOutputBadSites (X V Q))
local notation "unionAt" V Q o=>{y:NativeSite M.val|
  ∃s:SeedAt V Q,originalFullSeedOwner851 (sitesAt V Q) r s=o∧y∈sitesAt V Q s}

/-- Same raw owner key has precisely the original same
physical selected incident-site union. The potential geometry
is independent of held numerical fields and Qcopy. -/
theorem actualIntrinsicCanonicalOwnerSiteUnionJan02(o:↥B0):
    unionAt V Qcopy o.val=
      unionAt V' Qcopy' (actualIntrinsicCanonicalOwnerCrossEquivJan02 S V V' Qcopy Qcopy'
        v cut q r keys h0 h1 o).val:=by
  classical
  let o':=actualIntrinsicCanonicalOwnerCrossEquivJan02 S V V' Qcopy Qcopy'
    v cut q r keys h0 h1 o
  have hraw:R0 o.val=R1 o'.val:=actualIntrinsicCanonicalOwnerCrossRawJan02 S V V' Qcopy Qcopy'
    v cut q r keys h0 h1 o
  ext y
  constructor
  · rintro ⟨s,hs,hy⟩
    have h0:s.val∈R0 o.val:=Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
    have h1:s.val∈R1 o'.val:=hraw ▸ h0
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp h1
    refine ⟨a,(Finset.mem_filter.mp ha).2,?_⟩
    change y∈actualIntrinsicPotentialPhysicalSeedSitesJan02 S v cut V' Qcopy' a.val
    change y∈actualIntrinsicPotentialPhysicalSeedSitesJan02 S v cut V Qcopy s.val at hy
    rw [he,←actualIntrinsicPotentialPhysicalSeedSitesEqJan02 S v cut V Qcopy V' Qcopy']
    exact hy
  · rintro ⟨s,hs,hy⟩
    have h1:s.val∈R1 o'.val:=Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩,rfl⟩
    have h0:s.val∈R0 o.val:=hraw.symm ▸ h1
    obtain ⟨a,ha,he⟩:=Finset.mem_image.mp h0
    refine ⟨a,(Finset.mem_filter.mp ha).2,?_⟩
    change y∈actualIntrinsicPotentialPhysicalSeedSitesJan02 S v cut V Qcopy a.val
    change y∈actualIntrinsicPotentialPhysicalSeedSitesJan02 S v cut V' Qcopy' s.val at hy
    rw [he,actualIntrinsicPotentialPhysicalSeedSitesEqJan02 S v cut V Qcopy V' Qcopy']
    exact hy

/-- The original actual selected owner factors can therefore
be compared one by one by the exact raw owner key. The
per-owner equality uses the actual physical mandatory
factor replay theorem (same individual row/profile/likelihood
and actual geometry). No additional scalar normalization. -/
theorem actualIntrinsicCanonicalOwnerProductReplayJan02
    (f:↥B0→ℂ)(g:↥B1→ℂ)
    (hf:∀o,R0 o.val=R1 (actualIntrinsicCanonicalOwnerCrossEquivJan02 S V V' Qcopy Qcopy'
      v cut q r keys h0 h1 o).val→
      f o=g (actualIntrinsicCanonicalOwnerCrossEquivJan02 S V V' Qcopy Qcopy'
        v cut q r keys h0 h1 o)):
    (∏o:↥B0,f o)=(∏o:↥B1,g o):=by
  classical
  let e:=actualIntrinsicCanonicalOwnerCrossEquivJan02 S V V' Qcopy Qcopy'
    v cut q r keys h0 h1
  exact Fintype.prod_equiv e f g (fun o=>hf o
    (actualIntrinsicCanonicalOwnerCrossRawJan02 S V V' Qcopy Qcopy' v cut q r keys h0 h1 o))

end
end Step17Source.Occupied.Marked
