import Step05ActualFirstPrNoiseRareProtectedReadRoster432
import Mathlib.Tactic

/-! Original Lemma10.8 physical strict margins imply exact
fine/noise/q/chart optional scalar zero on the complete held
guard. The actual first hard2 reference estimates supplying these
margins are separate, no Gaussian probability or solver claim. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualChosenSeedSector851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualGeneratedSeedGeometry851
variable {n m:ℕ}[NeZero n][NeZero m]
variable {F B C K KLabel Z:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]

theorem actualFirstPrSmallProfileOne432 (χ:ℝ→ℝ)(a r:ℝ)
    (ha:0<a)(hr:0≤r)(hsmall:r≤a)
    (hχ:∀s,0≤s→s≤1→χ s=1):
    smallProfile χ a r=1:=by
  unfold smallProfile
  have hnon:0≤r/a:=div_nonneg hr ha.le
  have hle:r/a≤1:=(div_le_iff₀ ha).2 (by simpa using hsmall)
  exact hχ _ (sq_nonneg _) (by nlinarith)

variable (heldX:Z→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (χ:ℝ→ℝ)(δ W:ℝ)
variable (eligible required:ActualFirstRawDefaultKey432 F B→Bool)
variable (protector:Z→ActualFirstRawDefaultKey432 F B→ℂ)

theorem actualFirstPrFineDefaultZero432 (z:Z)(p:F)
    (hδ:0<δ)(ht:0<(heldX z).t)
    (hsmall:chord ((heldX z).fineGroup p)≤δ*(heldX z).t)
    (hχ:∀s,0≤s→s≤1→χ s=1):
    actualFirstRawDefaultOptional432 heldX χ δ W eligible required protector z (.inl p)=0:=by
  have hv:=actualFirstPrSmallProfileOne432 χ (δ*(heldX z).t)
    (chord ((heldX z).fineGroup p)) (mul_pos hδ ht) (Real.sqrt_nonneg _)
    hsmall hχ
  unfold actualFirstRawDefaultOptional432
  split <;> simp [actualFirstRawDefaultValue432,hv,actualFirstOptionalDefault432]

theorem actualFirstPrNoiseDefaultZero432 (z:Z)(b:B)
    (hW:0<W)(ht:0<(heldX z).t)
    (hsmall:chord ((heldX z).noiseGroup b)≤W*(heldX z).t)
    (hχ:∀s,0≤s→s≤1→χ s=1):
    actualFirstRawDefaultOptional432 heldX χ δ W eligible required protector z (.inr b)=0:=by
  have hv:=actualFirstPrSmallProfileOne432 χ (W*(heldX z).t)
    (chord ((heldX z).noiseGroup b)) (mul_pos hW ht) (Real.sqrt_nonneg _)
    hsmall hχ
  unfold actualFirstRawDefaultOptional432
  split <;> simp [actualFirstRawDefaultValue432,hv,actualFirstOptionalDefault432]

/-- Complete real incident physical fine test roster controls q, not
one chosen incidence. Suppressed q also zero optional by eligibility. -/
theorem actualFirstPrQValueOne432 (z:Z)(x:NativeSite n)
    (hsmall:∀p∈actualOriginalQIncidentFaceRoster432 (heldX z) x,
      chord ((heldX z).fineGroup p)≤(heldX z).t):
    actualOriginalQValue432 (heldX z) x=1:=by
  classical
  have hn:x∉actualOriginalFineBadSites (heldX z):=by
    intro hx
    obtain ⟨p,hp,hx⟩:=Finset.mem_biUnion.mp hx
    have hp':p∈actualOriginalQIncidentFaceRoster432 (heldX z) x:=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    exact (not_lt_of_ge (hsmall p hp')) (Finset.mem_filter.mp hp).2
  simp [actualOriginalQValue432,hn]

theorem actualFirstPrQOptionalZero432
    (selectedK:Finset KLabel)(support:KLabel→Finset (NativeSite n))
    (requiredQ:NativeSite n→Prop)(protectQ:Z→NativeSite n→ℂ)
    (z:Z)(x:NativeSite n)
    (hsmall:∀p∈actualOriginalQIncidentFaceRoster432 (heldX z) x,
      chord ((heldX z).fineGroup p)≤(heldX z).t):
    actualOriginalQOptionalScalar432 heldX selectedK support requiredQ protectQ z x=0:=by
  have hv:=actualFirstPrQValueOne432 heldX z x hsmall
  unfold actualOriginalQOptionalScalar432
  split <;> simp [actualFirstOptionalDefault432,hv]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstPrQOptionalZero432
