import ActualOldNativeOwnerProfileHaarFactorSplit432
import ActualOldNativeCompactLogHaarChart432
/-! Exact original pre-Haar profile with its chart and outer density
extension removed on the original sector. The outer rho equals one
on the genuine broad support, not merely bounded. The first three
physical fine/noise/flag factors are unchanged. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualChosenSeedSector851 XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeCurvatureChord851
open scoped BigOperators
noncomputable section
variable {F B C K:Type}[DecidableEq F][DecidableEq B][Fintype F][Fintype B]
variable {n m:ℕ}[NeZero n][NeZero m]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
 (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)(covered bad:Site n→Bool)
 (active:Link n→Bool)(rlink:Link n→ℝ)
local notation "Key"=>ActualOldNativeOwnerProfileKey432 F B n
local notation "pf"=>actualOldNativeOwnerPreHaarProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink

def actualOldNativeOwnerPreChartProfileValue432:Key→ℂ
  | .inl p=>if p∈Sf then largeProfile χ (δ*X.t) (chord (X.fineGroup p))
      else smallProfile χ (δ*X.t) (chord (X.fineGroup p))
  | .inr (.inl b)=>if b∈Sn then largeProfile χ (W*X.t) (chord (X.noiseGroup b))
      else smallProfile χ (W*X.t) (chord (X.noiseGroup b))
  | .inr (.inr (.inl x))=>if covered x then 1 else if bad x then 0 else 1
  | .inr (.inr (.inr _))=>1

theorem actualOldNativeOwnerPreHaarChartRemoval432
    (ha:0<cchart*X.t)(hχ:∀z,4≤z→χ z=0)
    (hrho:∀s:ℝ,0≤s→s≤2*(cchart*X.t) → rho s=1)
    (hAngle:∀e:Link n,0≤rlink e)
    (hBroad:∀e:Link n,active e=true→smallProfile χ (cchart*X.t) (rlink e)=1):
    ∏k:Key,pf k=∏k:Key,
      actualOldNativeOwnerPreChartProfileValue432 X χ δ W Sf Sn covered bad k:=by
  apply Finset.prod_congr rfl
  intro k _
  rcases k with p|k
  · rfl
  rcases k with b|k
  · rfl
  rcases k with x|k
  · rfl
  rcases k with e|e
  · by_cases he:active e=true
    · simp [actualOldNativeOwnerPreChartProfileValue432,actualOldNativeOwnerPreHaarProfileValue432,
        actualOldNativeOwnerProfileValue432,he,hBroad e he]
    · simp [actualOldNativeOwnerPreChartProfileValue432,actualOldNativeOwnerPreHaarProfileValue432,
        actualOldNativeOwnerProfileValue432,he]
  · by_cases he:active e=true
    · have hn:smallProfile χ (cchart*X.t) (rlink e)≠0:=by rw [hBroad e he];norm_num
      have hb:rlink e≤2*(cchart*X.t):=by
        by_contra! h
        have ht:2<rlink e/(cchart*X.t):=(lt_div_iff₀ ha).mpr h
        apply hn
        apply hχ
        nlinarith
      simp [actualOldNativeOwnerPreChartProfileValue432,actualOldNativeOwnerPreHaarProfileValue432,he,hrho _ (hAngle e) hb]
    · simp [actualOldNativeOwnerPreChartProfileValue432,actualOldNativeOwnerPreHaarProfileValue432,he]
theorem actualOldNativeOwnerPreChartProfileProduct432:
    (∏k:Key,actualOldNativeOwnerPreChartProfileValue432 X χ δ W Sf Sn covered bad k)=
      (∏p:F,if p∈Sf then (largeProfile χ (δ*X.t) (chord (X.fineGroup p)):ℂ)
        else (smallProfile χ (δ*X.t) (chord (X.fineGroup p)):ℂ))*
      (∏b:B,if b∈Sn then (largeProfile χ (W*X.t) (chord (X.noiseGroup b)):ℂ)
        else (smallProfile χ (W*X.t) (chord (X.noiseGroup b)):ℂ))*
      (∏x:Site n,if covered x then (1:ℂ) else if bad x then 0 else 1):=by
  simp only [ActualOldNativeOwnerProfileKey432,Fintype.prod_sum_type,actualOldNativeOwnerPreChartProfileValue432]
  simp <;> ring
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeOwnerPreHaarChartRemoval432

#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeOwnerPreChartProfileProduct432
