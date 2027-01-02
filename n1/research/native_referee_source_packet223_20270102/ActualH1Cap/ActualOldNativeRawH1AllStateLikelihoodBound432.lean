import ActualOldNativeRawReverseLikelihoodKeys432
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (U:Config n)(a:Site m→TagA)(b:Link m→TagB)

theorem actualOldNativeRawNatInvUnit432(k:ℕ):0≤(k:ℝ)⁻¹ ∧ (k:ℝ)⁻¹≤1:=by
  constructor
  · positivity
  · by_cases hk:k=0
    · simp [hk]
    · have h:1≤(k:ℝ):=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
      exact inv_le_one_of_one_le₀ h

theorem actualOldNativeRawSiteBranchWeightBound432(y:Site m)(tag:TagA):
    0≤actualOldNativeRawSiteBranchWeight432 G U y tag∧actualOldNativeRawSiteBranchWeight432 G U y tag≤1:=by
  classical
  unfold actualOldNativeRawSiteBranchWeight432
  split
  · unfold actualOldUniformReference432
    exact actualOldNativeRawNatInvUnit432 _
  · split
    · exact actualOldNativeRawNatInvUnit432 _
    · exact ⟨le_rfl,zero_le_one⟩

theorem actualOldNativeRawBondBranchWeightBound432(e:Link m)(tag:TagB):
    0≤actualOldNativeRawBondBranchWeight432 G U a e tag∧actualOldNativeRawBondBranchWeight432 G U a e tag≤1:=by
  classical
  unfold actualOldNativeRawBondBranchWeight432
  split
  · unfold actualOldUniformReference432
    exact actualOldNativeRawNatInvUnit432 _
  · refine ⟨rawBondWeightNonneg432 G e tag,?_⟩
    rw [←rawBondWeightUnit432 G e]
    exact Finset.single_le_sum (f:=fun t:TagB=>rawBondWeight432 G e t)
      (fun t _=>rawBondWeightNonneg432 G e t) (Finset.mem_univ _)

theorem actualOldNativeRawReverseLikelihoodBound432(l:Site m×Option (Fin 4)):
    0≤actualOldNativeRawReverseLikelihood432 G U a b l∧
    actualOldNativeRawReverseLikelihood432 G U a b l≤max (Fintype.card TagA:ℝ) (Fintype.card TagB:ℝ):=by
  rcases l with ⟨y,o⟩
  cases o with
  | none=>
    unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawSiteRelativeLikelihood432
    let h:=actualOldNativeRawSiteBranchWeightBound432 G U y (a y)
    refine ⟨mul_nonneg (by positivity) h.1,?_⟩
    calc
      _≤(Fintype.card TagA:ℝ)*1:=mul_le_mul_of_nonneg_left h.2 (by positivity)
      _≤_:=by simpa using (le_max_left (Fintype.card TagA:ℝ) (Fintype.card TagB:ℝ))
  | some μ=>
    unfold actualOldNativeRawReverseLikelihood432 actualOldNativeRawBondRelativeLikelihood432
    let h:=actualOldNativeRawBondBranchWeightBound432 G U a (y,μ) (b (y,μ))
    refine ⟨mul_nonneg (by positivity) h.1,?_⟩
    calc
      _≤(Fintype.card TagB:ℝ)*1:=mul_le_mul_of_nonneg_left h.2 (by positivity)
      _≤_:=by simpa using (le_max_right (Fintype.card TagA:ℝ) (Fintype.card TagB:ℝ))

theorem actualOldNativeRawReverseLikelihoodKeyBound432(l:ActualOldNativeReverseLikelihoodKey432 m):
    0≤actualOldNativeRawReverseLikelihoodKey432 G U a b l∧
    actualOldNativeRawReverseLikelihoodKey432 G U a b l≤max (Fintype.card TagA:ℝ) (Fintype.card TagB:ℝ):=
  actualOldNativeRawReverseLikelihoodBound432 G U a b _
#print axioms actualOldNativeRawReverseLikelihoodKeyBound432
end
end XuGap.ActualOldReverseRawTaggedPredictor432
