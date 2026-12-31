import OriginalActualLocalOwnerRawSeed851
import Mathlib.Tactic

/-! Literal original (10.10) nonzero chosen sector profiles.
The original assigned seed list is an optional profile decision,
not the threshold superset in the physical raw energy bound.
A true listed label injects into the appropriate native raw price,
and required strong locations cannot have a nonzero small profile. -/
namespace XuGap.ActualChosenSeedSector851
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
 ActualNativeOwnerSeedCount851 ActualCompleteFineReserve851 ActualLocalOwnerRawSeed851
open scoped BigOperators
noncomputable section

def smallProfile (χ:ℝ→ℝ)(a r:ℝ):ℝ:=χ ((r/a)^2)
def largeProfile (χ:ℝ→ℝ)(a r:ℝ):ℝ:=1-smallProfile χ a r

theorem actualLargeProfileLower (χ:ℝ→ℝ)(a r:ℝ)(ha:0<a)(hr:0≤r)
    (hχ:∀ z,0≤z→z≤1→χ z=1)(h:largeProfile χ a r≠0):a≤r:=by
  by_contra! hn
  have h0:0≤r/a:=div_nonneg hr ha.le
  have h1:r/a≤1:=(div_le_iff₀ ha).mpr (by linarith)
  have h2:(r/a)^2≤1:=by nlinarith
  apply h
  simp [largeProfile,smallProfile,hχ _ (sq_nonneg _) h2]

theorem actualSmallProfileUpper (χ:ℝ→ℝ)(a r:ℝ)(ha:0<a)
    (hχ:∀ z,4≤z→χ z=0)(h:smallProfile χ a r≠0):r≤2*a:=by
  by_contra! hn
  have h1:2≤r/a:=(le_div_iff₀ ha).mpr hn.le
  have hs:4≤(r/a)^2:=by nlinarith
  exact h (hχ _ hs)

theorem actualStrongMandatory (χ:ℝ→ℝ)(δ t r:ℝ)(hδ:0<δ)(ht:0<t)(hδt:2*δ≤1)
    (hχ:∀ z,4≤z→χ z=0)(hr:t<r):
    smallProfile χ (δ*t) r=0:=by
  by_contra h
  have hh:=actualSmallProfileUpper χ (δ*t) r (mul_pos hδ ht) hχ h
  nlinarith only [hh,hr,mul_le_mul_of_nonneg_right hδt ht.le]

variable {F B C K Flag:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq Flag]
 {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))

def actualChosenSeeds (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag):Finset (F⊕(B⊕Flag)):=
  Sf.disjSum (Sn.disjSum Bad)

omit [Fintype F] [Fintype B] [Fintype C] [Fintype K] [DecidableEq F] [DecidableEq B]
  [DecidableEq C] [DecidableEq Flag] [NeZero n] [NeZero m] in
theorem actualChosenSeedCard (Sf:Finset F)(Sn:Finset B)(Bad:Finset Flag):
    (actualChosenSeeds Sf Sn Bad).card=Sf.card+Sn.card+Bad.card:=by
  simp [actualChosenSeeds,add_assoc]

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] [NeZero m] in
theorem actualListedCountNativeSuperset (Sf Af:Finset F)(Sn Ab:Finset B)(Bad:Finset Flag)
    (δ W:ℝ)(hAf:Sf⊆Af)(hAb:Sn⊆Ab)
    (hf:∀ p∈Sf,δ*X.t≤chord (X.fineGroup p))
    (hn:∀ b∈Sn,W*X.t≤chord (X.noiseGroup b)):
    (actualChosenSeeds Sf Sn Bad).card≤actualN X Af Ab Bad δ W:=by
  classical
  have hF:Sf⊆weakFineSet X Af δ∪(S X∩Af):=by
    intro p hp
    by_cases h:chord (X.fineGroup p)≤X.t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAf hp,hf p hp,h⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_inter.mpr ⟨?_,hAf hp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h⟩
  have hB:Sn⊆noiseSeedSet X Ab W:=fun b hb=>Finset.mem_filter.mpr ⟨hAb hb,hn b hb⟩
  have hFcount:= (Finset.card_le_card hF).trans (Finset.card_union_le _ _)
  have hBcount:=Finset.card_le_card hB
  rw [actualChosenSeedCard,actualN]
  omega

omit [Fintype B] [Fintype C] [Fintype K] [DecidableEq B] [DecidableEq C] [DecidableEq Flag] [NeZero m] in
theorem actualSeedCountFromChosenProfiles (Sf Af:Finset F)(Sn Ab:Finset B)(Bad:Finset Flag)
    (χ:ℝ→ℝ)(δ W:ℝ)(hδ:0<δ)(hW:0<W)(ht:0<X.t)(hAf:Sf⊆Af)(hAb:Sn⊆Ab)
    (hχ:∀ z,0≤z→z≤1→χ z=1)
    (hf:∀ p∈Sf,largeProfile χ (δ*X.t) (chord (X.fineGroup p))≠0)
    (hn:∀ b∈Sn,largeProfile χ (W*X.t) (chord (X.noiseGroup b))≠0):
    (actualChosenSeeds Sf Sn Bad).card≤actualN X Af Ab Bad δ W:=
  actualListedCountNativeSuperset X Sf Af Sn Ab Bad δ W hAf hAb
    (fun p hp=>actualLargeProfileLower _ _ _ (mul_pos hδ ht) (Real.sqrt_nonneg _) hχ (hf p hp))
    (fun b hb=>actualLargeProfileLower _ _ _ (mul_pos hW ht) (Real.sqrt_nonneg _) hχ (hn b hb))

end
end XuGap.ActualChosenSeedSector851
#print axioms XuGap.ActualChosenSeedSector851.actualLargeProfileLower
#print axioms XuGap.ActualChosenSeedSector851.actualSmallProfileUpper
#print axioms XuGap.ActualChosenSeedSector851.actualStrongMandatory
#print axioms XuGap.ActualChosenSeedSector851.actualChosenSeedCard
#print axioms XuGap.ActualChosenSeedSector851.actualListedCountNativeSuperset
#print axioms XuGap.ActualChosenSeedSector851.actualSeedCountFromChosenProfiles
