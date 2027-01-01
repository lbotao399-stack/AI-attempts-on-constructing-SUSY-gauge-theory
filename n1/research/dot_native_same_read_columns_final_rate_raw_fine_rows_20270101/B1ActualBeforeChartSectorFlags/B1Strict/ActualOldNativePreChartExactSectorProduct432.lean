import ActualOldNativeOwnerPreHaarChartRemoval432
import ActualOldNativeAffectedSectorProfile432
/-! Exact actual registered pre-chart fine/noise product is the
original chosen-sector product, with the same raw scale v.t.
The input flag product is retained. Per-key cast equalities avoid
expanding the full registeredOrdinaryInput via matrix congruence. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualChosenSeedSector851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}
local instance b1PreChartSecN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1PreChartSecM:NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
 (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(cut:ℕ)
 (χ:ℝ→ℝ)(δ Wth:ℝ)(Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
 (covered bad:Site N.val→Bool)
local notation "X"=>registeredOrdinaryInput S step row v U Ubar W Q cut
local notation "PrTy"=>ActualOldNativeOwnerProfileKey432 (RegisteredFace N.val) (RegisteredBond M.val) N.val
theorem actualOldNativeRegisteredInputScale432:(X).t=v.t:=rfl
theorem actualOldNativePreChartExactSectorProduct432:
    (∏l:PrTy,actualOldNativeOwnerPreChartProfileValue432 X χ δ Wth Sf Sn covered bad l)=
      (actualOldNativeOriginalSectorProduct432 S step row v U Ubar W Q cut Sf Sn χ (δ*v.t) (Wth*v.t):ℂ)*
      ∏x:Site N.val,if covered x then (1:ℂ) else if bad x then 0 else 1:=by
  rw [actualOldNativeOwnerPreChartProfileProduct432]
  have ht:=actualOldNativeRegisteredInputScale432 S step row v U Ubar W Q cut
  have hF(p:RegisteredFace N.val):
      (if p∈Sf then (largeProfile χ (δ*(X).t) (chord ((X).fineGroup p)):ℂ)
        else (smallProfile χ (δ*(X).t) (chord ((X).fineGroup p)):ℂ))=
      (actualOldNativeFineSectorFactor432 S step row v U Ubar W Q cut Sf χ (δ*v.t) p:ℂ):=by
    rw [ht]
    by_cases hp:p∈Sf <;> simp [actualOldNativeFineSectorFactor432,smallProfile,largeProfile,hp]
  have hN(b:RegisteredBond M.val):
      (if b∈Sn then (largeProfile χ (Wth*(X).t) (chord ((X).noiseGroup b)):ℂ)
        else (smallProfile χ (Wth*(X).t) (chord ((X).noiseGroup b)):ℂ))=
      (actualOldNativeNoiseSectorFactor432 S step row v U Ubar W Q cut Sn χ (Wth*v.t) b:ℂ):=by
    rw [ht]
    by_cases hb:b∈Sn <;> simp [actualOldNativeNoiseSectorFactor432,smallProfile,largeProfile,hb]
  simp_rw [hF,hN]
  rw [←Complex.ofReal_prod,←Complex.ofReal_prod,←Complex.ofReal_mul]
  rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredInputScale432
#print axioms Step17Source.Occupied.Marked.actualOldNativePreChartExactSectorProduct432
