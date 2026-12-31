import OriginalActualInnerUnionMagnitude851

/-! Original output-face flagged magnitude belongs to exactly one
actual complete packing owner, via its own literal compulsory seed
incidence. The packet price is a restriction of that same once-per-face
bank. No multiplicity by incident seed or by output face labels. Source only. -/
namespace XuGap.ActualAllFlaggedOwnerCoverage851
open NativeSchwartz ActualSeedOwnerCardinality851 ActualInnerOwnerRefinement851
 ActualInnerUnionReserve851 ActualInnerUnionMagnitude851 ActualPhysicalRowPriceBinding851
 ActualNativeCurvatureChord851 ActualOwnerAllFlaggedMagnitude851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K:Type}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]
 [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq C]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

theorem actualSeedInOwnInner (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)(s:Seed)(x:Y)(hx:x∈sites s):
    actualInnerUnionMask sites r (originalFullSeedOwner851 sites r s) x=true:=by
  classical
  apply (actualInnerUnionMem sites r _ x).mpr
  refine ⟨actualInnerOwner sites r s,?_,?_⟩
  · exact Finset.mem_image.mpr ⟨s,(nativeOwnerMembership sites r _ s).mpr rfl,rfl⟩
  · apply (actualInnerMaskMem sites r _ x).mpr
    exact ⟨s,rfl,x,hx,by rw [dist_self]; linarith⟩

theorem actualFullInnerUnique (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)
    (A B:originalFullSeedComponent851 sites r)(x:Y)
    (ha:actualInnerUnionMask sites r A x=true)(hb:actualInnerUnionMask sites r B x=true):A=B:=by
  classical
  obtain ⟨a,ha0,hax⟩:=(actualInnerUnionMem sites r A x).mp ha
  obtain ⟨b,hb0,hbx⟩:=(actualInnerUnionMem sites r B x).mp hb
  have hab:=actualInnerMasksDisjoint sites r hr a b x hax hbx
  obtain ⟨s,hs,hsa⟩:=Finset.mem_image.mp ha0
  obtain ⟨t,ht,htb⟩:=Finset.mem_image.mp hb0
  have hst:=actualInnerSameFull sites r hr s t (hsa.trans (hab.trans htb.symm))
  exact ((nativeOwnerMembership sites r A s).mp hs).symm.trans
    (hst.trans ((nativeOwnerMembership sites r B t).mp ht))

/-- Exact magnitude equality for the whole physical output roster.
A flagged physical face requires its actual compulsory seed at the
chosen anchor; distinct seed occurrences are not summed. -/
theorem actualFullFlaggedMagnitudePartition (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)
    (coarse:C→Y)(hcover:∀q:C,X.tc<chord (X.coarseGroup q)→∃s:Seed,coarse q∈sites s):
    letI:=Classical.decEq (originalFullSeedComponent851 sites r)
    (∑ owner∈Finset.univ.image (originalFullSeedOwner851 sites r),
      ownedFlaggedMagnitude X (actualInnerUnionMask sites r owner) coarse)=
      flaggedMagnitude X Finset.univ:=by
  classical
  simp only [ownedFlaggedMagnitudeUniv X,flaggedMagnitude,flaggedOutputSet,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hf:X.tc<chord (X.coarseGroup q)
  · obtain ⟨s,hs⟩:=hcover q hf
    let A:=originalFullSeedOwner851 sites r s
    have hax:=actualSeedInOwnInner sites r hr s (coarse q) hs
    have hA:A∈Finset.univ.image (originalFullSeedOwner851 sites r):=
      Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    rw [if_pos hf,Finset.sum_eq_single A]
    · simp [hf,A,hax]
    · intro B _ hBA
      have hbx:actualInnerUnionMask sites r B (coarse q)≠true:=fun hbx=>
        hBA (actualFullInnerUnique sites r hr B A (coarse q) hbx hax)
      simp [hbx]
    · simp [hA]
  · simp [hf]

theorem actualPacketMagnitudeOwned (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)
    (coarse:C→Y)(P:Finset C)
    (hcover:∀q:C,X.tc<chord (X.coarseGroup q)→∃s:Seed,coarse q∈sites s):
    letI:=Classical.decEq (originalFullSeedComponent851 sites r)
    flaggedMagnitude X P≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 sites r),
      ownedFlaggedMagnitude X (actualInnerUnionMask sites r owner) coarse:=by
  classical
  rw [actualFullFlaggedMagnitudePartition X sites r hr coarse hcover]
  unfold flaggedMagnitude flaggedOutputSet
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
  · intro q _ _
    exact Real.sqrt_nonneg _

end
end XuGap.ActualAllFlaggedOwnerCoverage851
#print axioms XuGap.ActualAllFlaggedOwnerCoverage851.actualSeedInOwnInner
#print axioms XuGap.ActualAllFlaggedOwnerCoverage851.actualFullInnerUnique
#print axioms XuGap.ActualAllFlaggedOwnerCoverage851.actualFullFlaggedMagnitudePartition
#print axioms XuGap.ActualAllFlaggedOwnerCoverage851.actualPacketMagnitudeOwned
