import ActualOldNativeOwnerProfileHaarFactorSplit432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualChosenSeedSector851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][DecidableEq F][DecidableEq B]
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeRawPreHaarProfileBound432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
    (covered bad:Site n→Bool)(active:Link n→Bool)(rlink:Link n→ℝ)
    (hχ:∀ t,0≤χ t∧χ t≤1)(hρ:∀ t,0≤rho t∧rho t≤1)
    (key:ActualOldNativeOwnerProfileKey432 F B n):
    ‖actualOldNativeOwnerPreHaarProfileValue432 X χ rho δ W cchart Sf Sn
      covered bad active rlink key‖≤1:=by
  have hsmall(a r:ℝ):‖(smallProfile χ a r:ℂ)‖≤1:=by
    have h:=hχ ((r/a)^2)
    simpa [smallProfile,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have hlarge(a r:ℝ):‖(largeProfile χ a r:ℂ)‖≤1:=by
    have h:=hχ ((r/a)^2)
    rw [Complex.norm_real,Real.norm_eq_abs]
    unfold largeProfile smallProfile
    rw [abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith [h.1]
  rcases key with p|key
  · simp only [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerProfileValue432]
    split
    · exact hlarge _ _
    · exact hsmall _ _
  rcases key with b|key
  · simp only [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerProfileValue432]
    split
    · exact hlarge _ _
    · exact hsmall _ _
  rcases key with x|key
  · simp only [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerProfileValue432]
    split
    · simp
    split <;> simp
  rcases key with e|e
  · simp only [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerProfileValue432]
    split
    · exact hsmall _ _
    · simp
  · simp only [actualOldNativeOwnerPreHaarProfileValue432]
    split
    · have h:=hρ (rlink e)
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
    · simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPreHaarProfileBound432

namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
 XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualChosenSeedSector851
noncomputable section
variable {F B C K:Type}[Fintype F][Fintype B][DecidableEq F][DecidableEq B]
variable {n m:ℕ}[NeZero n][NeZero m]
theorem actualOldNativeRawPreHaarProfileRealNonneg432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
    (covered bad:Site n→Bool)(active:Link n→Bool)(rlink:Link n→ℝ)
    (hχ:∀ t,0≤χ t∧χ t≤1)(hρ:∀ t,0≤rho t∧rho t≤1)
    (key:ActualOldNativeOwnerProfileKey432 F B n):
    ∃ r:ℝ,0≤r∧actualOldNativeOwnerPreHaarProfileValue432 X χ rho δ W cchart Sf Sn
      covered bad active rlink key=(r:ℂ):=by
  have hsmall(a r:ℝ):0≤smallProfile χ a r:=(hχ _).1
  have hlarge(a r:ℝ):0≤largeProfile χ a r:=sub_nonneg.mpr (hχ _).2
  rcases key with p|key
  · simp only [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerProfileValue432]
    split
    · exact ⟨_,hlarge _ _,rfl⟩
    · exact ⟨_,hsmall _ _,rfl⟩
  rcases key with b|key
  · simp only [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerProfileValue432]
    split
    · exact ⟨_,hlarge _ _,rfl⟩
    · exact ⟨_,hsmall _ _,rfl⟩
  rcases key with x|key
  · simp only [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerProfileValue432]
    split
    · exact ⟨1,zero_le_one,by norm_num⟩
    split
    · exact ⟨0,le_rfl,by norm_num⟩
    · exact ⟨1,zero_le_one,by norm_num⟩
  rcases key with e|e
  · simp only [actualOldNativeOwnerPreHaarProfileValue432,actualOldNativeOwnerProfileValue432]
    split
    · exact ⟨_,hsmall _ _,rfl⟩
    · exact ⟨1,zero_le_one,by norm_num⟩
  · simp only [actualOldNativeOwnerPreHaarProfileValue432]
    split
    · exact ⟨rho (rlink e),(hρ _).1,rfl⟩
    · exact ⟨1,zero_le_one,by norm_num⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawPreHaarProfileRealNonneg432
