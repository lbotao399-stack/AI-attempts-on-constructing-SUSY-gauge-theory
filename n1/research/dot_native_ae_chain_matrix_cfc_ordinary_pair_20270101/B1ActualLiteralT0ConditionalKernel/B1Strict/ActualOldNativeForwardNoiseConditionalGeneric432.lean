import ActualOldNativeBlockNoiseKernelNormalization432
import ActualOldNativeRawJointTagWeight432
/-! Exact original raw predictor geometry with actual forward tags.
Finite coordinated tag law and actual coarse physical noise kernel
compose at fixed U. Literal T0 supplies the eligibility condition
in the separate native specialization. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (hδQ:G.δQ≤1)(β κ:ℝ)
def actualOldNativeForwardNoiseConditionalDensity432(U:Config n)(V:Config m):ℝ:=by
  classical
  exact ∑a:Site m→TagA,∑b:Link m→TagB,
    (actualOldNativeRawJointTagWeight432 G U a b)*
      (∏e:Link m,actualOldNativeNoiseKernelDensity432 β κ (rawPredictor432 G U a b hδQ e) (V e))

theorem actualOldNativeForwardNoiseConditionalNonneg432(U:Config n)(V:Config m):
    0≤actualOldNativeForwardNoiseConditionalDensity432 G hδQ β κ U V:=by
  classical
  unfold actualOldNativeForwardNoiseConditionalDensity432
  exact Finset.sum_nonneg (fun a _=>Finset.sum_nonneg (fun b _=>mul_nonneg
    (actualOldNativeRawJointTagWeightNonneg432 G U a b)
    (Finset.prod_nonneg (fun e _=>(actualOldNativeNoiseKernelDensityPositive432 β κ _ _).le))))

theorem actualOldNativeForwardNoiseConditionalUnit432(U:Config n)
    (hTag:∑a:Site m→TagA,∑b:Link m→TagB,actualOldNativeRawJointTagWeight432 G U a b=1):
    let K:=actualOldNativeForwardNoiseConditionalDensity432 G hδQ β κ U
    Integrable K (linkMeasure m) ∧ (∫V:Config m,K V ∂linkMeasure m)=1:=by
  classical
  intro K
  let F:=fun (a:Site m→TagA)(b:Link m→TagB)(V:Config m)=>
    (actualOldNativeRawJointTagWeight432 G U a b)*
      (∏e:Link m,actualOldNativeNoiseKernelDensity432 β κ (rawPredictor432 G U a b hδQ e) (V e))
  have hI(a:Site m→TagA)(b:Link m→TagB):Integrable (F a b) (linkMeasure m):=
    (actualOldNativeNoiseBlockKernelUnit432 m β κ (rawPredictor432 G U a b hδQ)).1.const_mul _
  have hUnit(a:Site m→TagA)(b:Link m→TagB):
      (∫V:Config m,F a b V ∂linkMeasure m)=actualOldNativeRawJointTagWeight432 G U a b:=by
    unfold F
    rw [integral_const_mul,(actualOldNativeNoiseBlockKernelUnit432 m β κ (rawPredictor432 G U a b hδQ)).2,mul_one]
  change Integrable (fun V=>∑a:Site m→TagA,∑b:Link m→TagB,F a b V) (linkMeasure m) ∧
    (∫V:Config m,∑a:Site m→TagA,∑b:Link m→TagB,F a b V ∂linkMeasure m)=1
  constructor
  · exact integrable_finset_sum _ (fun a _=>integrable_finset_sum _ (fun b _=>hI a b))
  · rw [integral_finset_sum _ (fun a _=>integrable_finset_sum _ (fun b _=>hI a b))]
    calc
      _=∑a:Site m→TagA,∑b:Link m→TagB,actualOldNativeRawJointTagWeight432 G U a b:=by
        apply Finset.sum_congr rfl
        intro a _
        rw [integral_finset_sum _ (fun b _=>hI a b)]
        exact Finset.sum_congr rfl (fun b _=>hUnit a b)
      _=1:=hTag
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeForwardNoiseConditionalNonneg432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeForwardNoiseConditionalUnit432
