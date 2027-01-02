import OriginalActualFullSelectedGuardedMagnitudeReserve851
import Mathlib.Tactic

/-! Exact live mandatory condition implies every actual owner
profile and likelihood label in the literal finite generated
product is nonzero. This is the numerical-owner domain, not a
global positivity assertion for all Gaussian z. -/
noncomputable section
namespace XuGap.ActualGeneratedComponentIntegrated851
open NativeSchwartz ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
open scoped BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr ι:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (β:ℂ)(z:ι→ℝ)(live:actualMandatoryLive G V β z)
variable (o:originalFullSeedComponent851 G.sites G.r)

theorem actualFirstMandatoryLiveAllValue432
    (l:PhysicalMandatory (F:=F)(B:=B)(C:=C)(K0:=K)(De:=De)(Tag:=Tag)(Pr:=Pr) G.selected)
    (hl:l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors):
    actualMandatoryValue G V β l z≠0:=by
  classical
  intro hz
  apply live
  rw [Finset.prod_eq_zero hl hz,zero_mul]

theorem actualFirstMandatoryLiveProfile432
    (p:Pr)(hp:p∈generatedProfileRows G.sites G.r o G.kindPr G.anchorsPr):
    V.profile z p≠0:=by
  classical
  let l:PhysicalMandatory (F:=F)(B:=B)(C:=C)(K0:=K)(De:=De)(Tag:=Tag)(Pr:=Pr) G.selected :=
    .inr (.inr (.inr p))
  have hh:= (originalFullMandatoryQueryMem851 G.sites G.r G.kindPr G.anchorsPr o p).mp hp
  obtain ⟨s,hs,hnear⟩:=hh
  have hmem:l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,s,?_⟩
    simpa [l,ActualOwnerGeometry.kind,ActualOwnerGeometry.anchors,
      physicalMandatoryKind,physicalMandatoryAnchors,originalFullMandatoryNear851] using hnear
  exact actualFirstMandatoryLiveAllValue432 G V β z live l hmem

theorem actualFirstMandatoryLiveLikelihood432
    (p:Tag)(hp:p∈generatedLikelihoodRows G.sites G.r o G.anchorsTag):
    V.likelihood z p≠0:=by
  classical
  let l:PhysicalMandatory (F:=F)(B:=B)(C:=C)(K0:=K)(De:=De)(Tag:=Tag)(Pr:=Pr) G.selected :=
    .inr (.inr (.inl p))
  have hh:= (originalFullMandatoryQueryMem851 G.sites G.r
    (fun _=>OriginalShortMandatoryKind851.likelihood) G.anchorsTag o p).mp hp
  obtain ⟨s,hs,hnear⟩:=hh
  have hmem:l∈originalFullMandatoryAll851 G.sites G.r G.kind G.anchors:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,s,?_⟩
    simpa [l,ActualOwnerGeometry.kind,ActualOwnerGeometry.anchors,
      physicalMandatoryKind,physicalMandatoryAnchors,originalFullMandatoryNear851] using hnear
  have hn:=actualFirstMandatoryLiveAllValue432 G V β z live l hmem
  intro hz
  apply hn
  simp [l,actualMandatoryValue,physicalMandatoryValue,hz]

end XuGap.ActualGeneratedComponentIntegrated851
