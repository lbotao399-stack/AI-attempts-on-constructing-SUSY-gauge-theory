import XuGap.ActualU03KIncidenceQSuppression948
import XuGap.ActualU03LiteralThresholdIncidence948

/-! Actual original §11.1 hard K coverage and the q complement,
on the literal physical flag set. No second imposed q test after
default factors are removed. -/
namespace XuGap.ActualU03IntactPhysicalKCoverage948
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairBadFacePrice948
open XuGap.ActualU03TypedSeedRoster948 XuGap.ActualU03SeedComponentOwner948
open XuGap.ActualU03KIncidenceQSuppression948 XuGap.ActualU03LiteralThresholdIncidence948
variable {L n:ℕ} [NeZero n] [NeZero (L*n)]
noncomputable section

omit [NeZero n] in theorem actual_K_coverage_iff {ι:Type*}(K:ι→IncomingKGeometry L n)(Ks:Finset ι)
    (U:Config (L*n))(t:ℝ)
    (hlocal:∀ i∈Ks,(K i).assigned=actualFlagSites t U∩(K i).original):
    (Ks.biUnion fun i=>(K i).assigned)=actualFlagSites t U ↔
    ∀ x,qEligible K Ks x→x∉actualFlagSites t U:=by
  classical
  constructor
  · intro h x hx hb
    rw [←h] at hb
    obtain ⟨i,hi,hxa⟩:=Finset.mem_biUnion.mp hb
    exact hx i hi ((K i).assigned_subset hxa)
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,hxa⟩:=Finset.mem_biUnion.mp hx
      rw [hlocal i hi] at hxa
      exact (Finset.mem_inter.mp hxa).1
    · intro hx
      have hn:¬qEligible K Ks x:=fun hq=>h x hq hx
      unfold qEligible at hn
      push_neg at hn
      obtain ⟨i,hi,hxi⟩:=hn
      exact Finset.mem_biUnion.mpr ⟨i,hi,by rw [hlocal i hi]; exact Finset.mem_inter.mpr ⟨hx,hxi⟩⟩

theorem actual_intact_K_seed_owner (b:ℕ)(χ:ℝ→ℝ)(t δ:ℝ)(U:Config (L*n))
    (Sf:Finset (FlagFace (L*n)))(Sn:Finset (NoiseBond n))(Dout:Finset (Site n))
    (K:IncomingKGeometry L n)(ha:K.assigned=actualFlagSites t U∩K.original)
    (ht:0<t)(hδ:0<δ)(hδ':δ<1/2)(hχ:∀ x≥4,χ x=0)
    (hn:actualFineSector χ t δ U Sf≠0):
    ∃ p:FlagFace (L*n),p∈Sf ∧ ¬Disjoint K.integration
      (ownerSupport b (seedComponent b (typedSeeds Sf Sn Dout) (Sum.inl p))):=by
  apply actual_K_incident_seed_owner b Sf Sn Dout K
  intro x hx
  rw [ha] at hx
  exact actual_intact_sector_incidence χ t δ U Sf ht hδ hδ' hχ hn x (Finset.mem_inter.mp hx).1

end
end XuGap.ActualU03IntactPhysicalKCoverage948
#print axioms XuGap.ActualU03IntactPhysicalKCoverage948.actual_K_coverage_iff
#print axioms XuGap.ActualU03IntactPhysicalKCoverage948.actual_intact_K_seed_owner
