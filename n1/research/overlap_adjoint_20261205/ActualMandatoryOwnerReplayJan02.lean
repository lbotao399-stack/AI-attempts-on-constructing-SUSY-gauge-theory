import ActualOldReverseLocalOwnerScalarWeight432

/-! Exact original per-key mandatory owner scalar equality on the
same actual selected geometry. No owner recomputation and no division
by a live or zero likelihood. The actual physical per-key numerical
source and complete own-trace read receipts enter below. Source-only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 NativeSchwartz
  ActualSelectedEnergyRoster851 ActualSeedOwnerCardinality851
  ActualInnerUnionReserve851 ActualGeneratedMandatorySplit851
  ActualEnergyOccurrence851 ActualSixPhysicalRows851
open scoped BigOperators
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr ι : Type}
 [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed] [Fintype F] [Fintype B]
 [Fintype C] [Fintype K] [Fintype A] [Fintype H] [Fintype De] [Fintype Tag]
 [Fintype Pr] [DecidableEq C] [DecidableEq Fr] [Fintype ι] [DecidableEq ι]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (V:ActualOwnerValues (Z:=ι→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))
local notation "Mand" => PhysicalMandatory (F:=F)(B:=B)(C:=C)(K0:=K)
  (De:=De)(Tag:=Tag)(Pr:=Pr) G.selected
local notation "Own" => originalFullSeedComponent851 G.sites G.r
local notation "Keys" o => originalFullMandatoryQueries851 G.sites G.r G.kind G.anchors o
variable (β:ℂ) (z z':ι→ℝ)

/-- The original raw/affine current/affine mean are exactly three
different energy labels. Affine amplitudes are already weighted.
Other actual mandatory leaves have the original scalar formula. -/
theorem actualMandatoryKeyReplayJan02(l:Mand)
    (hraw:∀e, l=.inl e → ∀ p,e.val.2=.inl p →
      rawValue (V.rows z e.val.1) p=rawValue (V.rows z' e.val.1) p)
    (hcur:∀e,l=.inl e → ∀ a,e.val.2=.inr (.inl a) →
      V.cur z e.val.1 a=V.cur z' e.val.1 a)
    (hmean:∀e,l=.inl e → ∀ a,e.val.2=.inr (.inr a) →
      V.mean z e.val.1 a=V.mean z' e.val.1 a)
    (hdet:∀d,l=.inr (.inl d)→V.detLog z d=V.detLog z' d)
    (htag:∀t,l=.inr (.inr (.inl t))→V.likelihood z t=V.likelihood z' t)
    (hpr:∀p,l=.inr (.inr (.inr p))→V.profile z p=V.profile z' p):
    actualMandatoryValue G V β l z=actualMandatoryValue G V β l z':=by
  classical
  rcases l with e|d|t|p
  · unfold actualMandatoryValue physicalMandatoryValue
    simp only [Sum.elim_inl]
    rcases hq:e.val.2 with p|a|a
    · simp only [energyValue,hq]
      rw [hraw e rfl p hq]
    · simp only [energyValue,hq]
      rw [hcur e rfl a hq]
    · simp only [energyValue,hq]
      rw [hmean e rfl a hq]
  · simp only [actualMandatoryValue,physicalMandatoryValue,Sum.elim_inr,Sum.elim_inl]
    rw [hdet d rfl]
  · simp only [actualMandatoryValue,physicalMandatoryValue,Sum.elim_inr,Sum.elim_inl]
    rw [htag t rfl]
  · simp only [actualMandatoryValue,physicalMandatoryValue,Sum.elim_inr]
    exact hpr p rfl

theorem actualMandatoryOwnerReplayJan02(o:Own)
    (hraw:∀e, (.inl e:Mand)∈Keys o→∀p,e.val.2=.inl p→
      rawValue (V.rows z e.val.1) p=rawValue (V.rows z' e.val.1) p)
    (hcur:∀e, (.inl e:Mand)∈Keys o→∀a,e.val.2=.inr (.inl a)→
      V.cur z e.val.1 a=V.cur z' e.val.1 a)
    (hmean:∀e, (.inl e:Mand)∈Keys o→∀a,e.val.2=.inr (.inr a)→
      V.mean z e.val.1 a=V.mean z' e.val.1 a)
    (hdet:∀d, (.inr (.inl d):Mand)∈Keys o→V.detLog z d=V.detLog z' d)
    (htag:∀t, (.inr (.inr (.inl t)):Mand)∈Keys o→V.likelihood z t=V.likelihood z' t)
    (hpr:∀p, (.inr (.inr (.inr p)):Mand)∈Keys o→V.profile z p=V.profile z' p)
    (hsg:V.sg z=V.sg z'):
    actualOldReverseSelectedOwnerFactor432 G V β o z=
      actualOldReverseSelectedOwnerFactor432 G V β o z':=by
  classical
  unfold actualOldReverseSelectedOwnerFactor432
  congr 1
  · apply Finset.prod_congr rfl
    intro l hl
    exact actualMandatoryKeyReplayJan02 G V β z z' l
      (fun e he p hp=>hraw e (he ▸ hl) p hp)
      (fun e he a ha=>hcur e (he ▸ hl) a ha)
      (fun e he a ha=>hmean e (he ▸ hl) a ha)
      (fun d hd=>hdet d (hd ▸ hl))
      (fun t ht=>htag t (ht ▸ hl))
      (fun p hp=>hpr p (hp ▸ hl))
  · simp only [actualFrozenValue,hsg]
section Cross
variable {ι':Type}[Fintype ι'][DecidableEq ι']
variable (V':ActualOwnerValues (Z:=ι'→ℝ)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(De:=De)(Tag:=Tag)(Pr:=Pr))(z':ι'→ℝ)
theorem actualMandatoryKeyCrossReplayJan02(l:Mand)
    (hraw:∀e, l=.inl e → ∀ p,e.val.2=.inl p →
      rawValue (V.rows z e.val.1) p=rawValue (V'.rows z' e.val.1) p)
    (hcur:∀e,l=.inl e → ∀ a,e.val.2=.inr (.inl a) →
      V.cur z e.val.1 a=V'.cur z' e.val.1 a)
    (hmean:∀e,l=.inl e → ∀ a,e.val.2=.inr (.inr a) →
      V.mean z e.val.1 a=V'.mean z' e.val.1 a)
    (hdet:∀d,l=.inr (.inl d)→V.detLog z d=V'.detLog z' d)
    (htag:∀t,l=.inr (.inr (.inl t))→V.likelihood z t=V'.likelihood z' t)
    (hpr:∀p,l=.inr (.inr (.inr p))→V.profile z p=V'.profile z' p):
    actualMandatoryValue G V β l z=actualMandatoryValue G V' β l z':=by
  classical
  rcases l with e|d|t|p
  · unfold actualMandatoryValue physicalMandatoryValue
    simp only [Sum.elim_inl]
    rcases hq:e.val.2 with p|a|a
    · simp only [energyValue,hq]
      rw [hraw e rfl p hq]
    · simp only [energyValue,hq]
      rw [hcur e rfl a hq]
    · simp only [energyValue,hq]
      rw [hmean e rfl a hq]
  · simp only [actualMandatoryValue,physicalMandatoryValue,Sum.elim_inr,Sum.elim_inl]
    rw [hdet d rfl]
  · simp only [actualMandatoryValue,physicalMandatoryValue,Sum.elim_inr,Sum.elim_inl]
    rw [htag t rfl]
  · simp only [actualMandatoryValue,physicalMandatoryValue,Sum.elim_inr]
    exact hpr p rfl

theorem actualMandatoryOwnerCrossReplayJan02(o:Own)
    (hraw:∀e, (.inl e:Mand)∈Keys o→∀p,e.val.2=.inl p→
      rawValue (V.rows z e.val.1) p=rawValue (V'.rows z' e.val.1) p)
    (hcur:∀e, (.inl e:Mand)∈Keys o→∀a,e.val.2=.inr (.inl a)→
      V.cur z e.val.1 a=V'.cur z' e.val.1 a)
    (hmean:∀e, (.inl e:Mand)∈Keys o→∀a,e.val.2=.inr (.inr a)→
      V.mean z e.val.1 a=V'.mean z' e.val.1 a)
    (hdet:∀d, (.inr (.inl d):Mand)∈Keys o→V.detLog z d=V'.detLog z' d)
    (htag:∀t, (.inr (.inr (.inl t)):Mand)∈Keys o→V.likelihood z t=V'.likelihood z' t)
    (hpr:∀p, (.inr (.inr (.inr p)):Mand)∈Keys o→V.profile z p=V'.profile z' p)
    (hsg:V.sg z=V'.sg z'):
    actualOldReverseSelectedOwnerFactor432 G V β o z=
      actualOldReverseSelectedOwnerFactor432 G V' β o z':=by
  classical
  unfold actualOldReverseSelectedOwnerFactor432
  congr 1
  · apply Finset.prod_congr rfl
    intro l hl
    exact actualMandatoryKeyCrossReplayJan02 G V β z V' z' l
      (fun e he p hp=>hraw e (he ▸ hl) p hp)
      (fun e he a ha=>hcur e (he ▸ hl) a ha)
      (fun e he a ha=>hmean e (he ▸ hl) a ha)
      (fun d hd=>hdet d (hd ▸ hl))
      (fun t ht=>htag t (ht ▸ hl))
      (fun p hp=>hpr p (hp ▸ hl))
  · simp only [actualFrozenValue,hsg]
end Cross
end
end XuGap.ActualGeneratedComponentIntegrated851
