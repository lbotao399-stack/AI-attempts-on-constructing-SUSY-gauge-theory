import XuGap.OriginalNativeBondTagsMeas944
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact full physical site/bond/tree reference roster in original
§7.1. The bond conditional uses one shared complete site-frame tuple;
no independent frame at a second occurrence of a physical endpoint. -/
namespace XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config)
noncomputable section
variable {n m:ℕ} {A B T:Type} [Fintype A] [Fintype B] [Fintype T]

abbrev OriginalWholeTag944 (m:ℕ) (A B T:Type):Type:=
  (Site m → A) × ((Link m → B) × T)

def originalWholeWeight944 (s:Config n → Site m → A → ℝ)
    (b:Config n → (Site m → A) → Link m → B → ℝ)
    (t:Config n → (Site m → A) → (Link m → B) → T → ℝ)
    (U:Config n) (r:OriginalWholeTag944 m A B T):ℝ:=
  (∏ y,s U y (r.1 y))*(∏ e,b U r.1 e (r.2.1 e))*t U r.1 r.2.1 r.2.2

omit [Fintype A] [Fintype B] [Fintype T] in
theorem originalWholeWeightNonneg944 (s:Config n → Site m → A → ℝ)
    (b:Config n → (Site m → A) → Link m → B → ℝ)
    (t:Config n → (Site m → A) → (Link m → B) → T → ℝ)
    (hs:∀ U y i,0≤s U y i) (hb:∀ U i e j,0≤b U i e j)
    (ht:∀ U i j k,0≤t U i j k) (U:Config n) (r:OriginalWholeTag944 m A B T):
    0≤originalWholeWeight944 s b t U r:=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun y _=>hs U y _) (Finset.prod_nonneg fun e _=>hb U _ e _)) (ht U _ _ _)

theorem originalWholeWeightUnit944 (s:Config n → Site m → A → ℝ)
    (b:Config n → (Site m → A) → Link m → B → ℝ)
    (t:Config n → (Site m → A) → (Link m → B) → T → ℝ)
    (hs:∀ U y,∑ i,s U y i=1) (hb:∀ U i e,∑ j,b U i e j=1)
    (ht:∀ U i j,∑ k,t U i j k=1) (U:Config n):
    ∑ r:OriginalWholeTag944 m A B T,originalWholeWeight944 s b t U r=1:=by
  classical
  unfold originalWholeWeight944
  simp only [OriginalWholeTag944,Fintype.sum_prod_type]
  have hB (i:Site m→A):(∑ j:Link m→B,∏ e,b U i e (j e))=1:=by
    rw [←Fintype.prod_sum]
    simp_rw [hb U i,Finset.prod_const_one]
  have hS:(∑ i:Site m→A,∏ y,s U y (i y))=1:=by
    rw [←Fintype.prod_sum]
    simp_rw [hs U,Finset.prod_const_one]
  have hT (i:Site m→A) (j:Link m→B):
      (∑ k:T,(∏ y,s U y (i y))*(∏ e,b U i e (j e))*t U i j k)=
      (∏ y,s U y (i y))*(∏ e,b U i e (j e)):=by
    rw [←Finset.mul_sum,ht,mul_one]
  have hJ (i:Site m→A):
      (∑ j:Link m→B,(∏ y,s U y (i y))*(∏ e,b U i e (j e)))=(∏ y,s U y (i y)):=by
    rw [←Finset.mul_sum,hB,mul_one]
  simp_rw [hT,hJ]
  exact hS

omit [Fintype A] [Fintype B] [Fintype T] in
theorem originalWholeWeightMeas944 (s:Config n → Site m → A → ℝ)
    (b:Config n → (Site m → A) → Link m → B → ℝ)
    (t:Config n → (Site m → A) → (Link m → B) → T → ℝ)
    (hs:∀ y i,Measurable (fun U=>s U y i)) (hb:∀ i e j,Measurable (fun U=>b U i e j))
    (ht:∀ i j k,Measurable (fun U=>t U i j k)) (r:OriginalWholeTag944 m A B T):
    Measurable (fun U=>originalWholeWeight944 s b t U r):=by
  unfold originalWholeWeight944
  refine (Measurable.mul ?_ ?_).mul (ht _ _ _)
  · exact Finset.measurable_prod _ (fun y _=>hs y _)
  · exact Finset.measurable_prod _ (fun e _=>hb _ e _)

theorem originalWholePredictorLaw944 (y:ℝ) (hy:0≤y)
    (s:Config n → Site m → A → ℝ) (b:Config n → (Site m → A) → Link m → B → ℝ)
    (t:Config n → (Site m → A) → (Link m → B) → T → ℝ)
    (hs:∀ U y,∑ i,s U y i=1) (hb:∀ U i e,∑ j,b U i e j=1)
    (ht:∀ U i j,∑ k,t U i j k=1)
    (hsp:∀ U y i,0≤s U y i) (hbp:∀ U i e j,0≤b U i e j)
    (htp:∀ U i j k,0≤t U i j k)
    (hsm:∀ y i,Measurable (fun U=>s U y i)) (hbm:∀ i e j,Measurable (fun U=>b U i e j))
    (htm:∀ i j k,Measurable (fun U=>t U i j k))
    (Q:Config n → OriginalWholeTag944 m A B T → Config m)
    (hQ:∀ r e,Measurable (fun U=>Q U r e)):
    let K:=originalNativeBondWithTags944 y (originalWholeWeight944 s b t) Q
    Measurable (Function.uncurry K) ∧ (∀ U V,0≤K U V) ∧
      ∀ U,(∫ V,K U V ∂ActualFiniteSU2OverlapU01.linkMeasure m)=1:=by
  dsimp only
  exact ⟨originalNativeBondWithTagsMeasurable944 y _ Q (originalWholeWeightMeas944 s b t hsm hbm htm) hQ,
    originalNativeBondWithTagsPositive944 y hy _ Q (originalWholeWeightNonneg944 s b t hsp hbp htp),
    originalNativeBondWithTagsUnit944 y hy _ Q (originalWholeWeightUnit944 s b t hs hb ht)⟩

#print axioms originalWholeWeightNonneg944
#print axioms originalWholeWeightUnit944
#print axioms originalWholeWeightMeas944
#print axioms originalWholePredictorLaw944
end
end XuGap
