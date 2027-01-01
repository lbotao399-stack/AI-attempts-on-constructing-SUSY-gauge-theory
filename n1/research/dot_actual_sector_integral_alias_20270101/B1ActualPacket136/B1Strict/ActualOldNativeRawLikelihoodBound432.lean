import ActualOldNativeRawReverseLikelihoodKeys432
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (U:Config n)(a:Site m→TagA)(b:Link m→TagB)
theorem actualOldNativeRawSiteBranchBounds432(y:Site m)(tag:TagA):
    0≤actualOldNativeRawSiteBranchWeight432 G U y tag∧actualOldNativeRawSiteBranchWeight432 G U y tag≤1:=by
  classical
  unfold actualOldNativeRawSiteBranchWeight432
  split
  · unfold actualOldUniformReference432
    have h:(1:ℝ)≤Fintype.card TagA:=by exact_mod_cast Fintype.card_pos (α:=TagA)
    exact ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ h⟩
  · split
    · rename_i h
      have hm:tag∈Finset.univ.filter (rawSiteEligible432 G U y):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      have hC:(1:ℝ)≤(Finset.univ.filter (rawSiteEligible432 G U y)).card:=by
        exact_mod_cast Finset.card_pos.mpr ⟨tag,hm⟩
      exact ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ hC⟩
    · simp
theorem actualOldNativeRawBondBranchBounds432(e:Link m)(tag:TagB):
    0≤actualOldNativeRawBondBranchWeight432 G U a e tag∧actualOldNativeRawBondBranchWeight432 G U a e tag≤1:=by
  classical
  unfold actualOldNativeRawBondBranchWeight432
  split
  · unfold actualOldUniformReference432
    have h:(1:ℝ)≤Fintype.card TagB:=by exact_mod_cast Fintype.card_pos (α:=TagB)
    exact ⟨inv_nonneg.mpr (by positivity),inv_le_one_of_one_le₀ h⟩
  · refine ⟨rawBondWeightNonneg432 G e tag,?_⟩
    rw [←rawBondWeightUnit432 G e]
    exact Finset.single_le_sum (fun i _=>rawBondWeightNonneg432 G e i) (Finset.mem_univ tag)
theorem actualOldNativeRawReverseLikelihoodBound432(l:Site m×Option (Fin 4)):
    0≤actualOldNativeRawReverseLikelihood432 G U a b l∧
    actualOldNativeRawReverseLikelihood432 G U a b l≤max (Fintype.card TagA:ℝ) (Fintype.card TagB:ℝ):=by
  rcases l with ⟨y,μ⟩
  cases μ with
  | none =>
    have h:=actualOldNativeRawSiteBranchBounds432 G U y (a y)
    unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawSiteRelativeLikelihood432
    exact ⟨mul_nonneg (by positivity) h.1,(mul_le_of_le_one_right (by positivity) h.2).trans (le_max_left _ _)⟩
  | some i =>
    have h:=actualOldNativeRawBondBranchBounds432 G U a (y,i) (b (y,i))
    unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawBondRelativeLikelihood432
    exact ⟨mul_nonneg (by positivity) h.1,(mul_le_of_le_one_right (by positivity) h.2).trans (le_max_right _ _)⟩
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeRawReverseLikelihoodBound432
